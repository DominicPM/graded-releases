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
          reports them. *)
  joined : joined option;
      (** Set when the new text only imports, so that the theory was joined
          over the imports at hand, as an importer that only imports is,
          rather than checked by loading every theory it imports. *)
}
(** What checking an edit found, and what that finding rests on. *)

type edit = private {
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
  mutable destination_installed : bool;
      (** Whether the edit installed its destination. *)
  mutable destination_sync : Research_commit.staged option;
      (** A destination installed but still needing directory synchronisation. *)
  mutable removal : removal;
      (** The durable-removal state of the move source or deleted file. *)
  mutable state : state;
      (** Changed, like the other mutable fields, only by the application
          holding the workspace's commit lock, and then under the
          environment's [state_lock] mutex. *)
  applications : int Atomic.t;  (** The applications of the edit running or waiting for the lock. *)
}

val base : edit -> Graded.Source.t
(** The text the edit replaces, at its current URI and version. *)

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
    [delete {baseDigest}]; a deletion takes no other member. *)

val decode_file : Graded_wire.Json.t -> file
(** A file edit from those members of an object. *)

(** {1 Preparing} *)

val unsaved : Research_environment.t -> string list -> string list
(** The URIs among these whose theory has a live editor buffer differing from
    its file, as the language server answers {!Research_socket.unsaved}. *)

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
    file beneath a failed import, with that import's failure. No edit is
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

val hint_page : Research_environment.t -> string -> offset:int -> edit -> Graded_wire.Json.t
(** One page of an edit's hints and the counts for the full list. *)

val prepared_receipt : ?hint_limit:int -> string -> edit -> Graded_wire.Json.t
(** What preparing reports of an edit under its token, its [warnings] among
    it, each rendered as a diagnostic, and as [joined], for a file joined
    rather than checked, [{status: "imports only", unjoinedImports,
    uncheckedReferences}], or else [null]. *)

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

val status : ?hint_limit:int -> string -> edit -> Graded_wire.Json.t
(** An edit's state, under its token. *)

val status_with_source : ?hint_limit:int -> Research_environment.t -> string -> include_source:bool -> edit -> Graded_wire.Json.t
(** {!status} read under the environment's state mutex, which an
    application holds only while changing the edit's state, with the exact
    text before and after the edit when [include_source]. *)

val batch_receipt : string -> (edit * Graded_wire.Json.t) list -> Graded_wire.Json.t
(** A batch's state from its members, each with the {!status} to report. *)

(** {1 Applying} *)

val apply : Research_environment.t -> token:string -> key:string -> edit -> Graded_wire.Json.t
(** Apply a standalone edit under the idempotency key, replacing its
    destination and, for a move, then removing its digest-checked source, or
    removing the digest-checked file it deletes and synchronising its
    directory; an
    edit already applied under the key is answered with its status, and a
    fresh application's receipt adds [refreshed], whether it rechecked the
    edit.

    Before waiting for the workspace's commit lock
    ({!Research_commit.with_application}), the edit's dependencies are
    verified, reading only the files whose stamps changed since preparation,
    and the importer index is brought up to date. Under the lock the same
    checks read only the files changed meanwhile, and one scan of the root
    serves both importer guards.

    A stale edit, one whose dependency or importer closure has changed since
    its check, is checked again, as {!refresh} checks it, with its importers
    when they were checked before: first before waiting for the lock, unless
    another application of it is under way, so that other applications go
    on meanwhile, and then, if what that check read has changed by the time
    the lock is held, again under the lock, where no other application can
    change it before the edit is published. The edit is published only on a
    check whose every observation still holds under the lock, and adopts
    that check's {!verdict}; the receipt then adds [dependantsChecked] and
    the importers' report as [dependants], as preparing reports them. A
    recheck that fails refuses the application with the code and
    diagnostics preparing gives, such as [commit.breaks], having changed
    nothing, and leaves the edit stale; [commit.dependency_changed] remains
    only for a file changed by a writer outside the lock during the recheck
    under it. A recheck does not loosen the soundness criterion: a
    dependency changed in any way, however unrelated to the edit it seems,
    is checked again, since an added declaration, notation, instance or
    simplification rule can change how the edit's text elaborates. While the
    recheck holds the lock, other applications wait for it in arrival order;
    preparation, experiments and reads do not take the lock. A recheck
    spends the call's time limit as preparing does.

    The wait for the lock polls the request's control, so its time limit and cancellation
    stop it with nothing changed. An application resuming an edit that
    already changed a file guards only the files it still changes: its
    dependencies and importer closure, which other applications may have
    changed since, are not checked again. A
    destination or move source with unsaved changes in the editor is refused
    with [commit.unsaved], identifying the affected source URI or URIs in
    the error text. A service no editor is attached to asks the
    language server serving the root, if any, through
    {!Research_socket.unsaved}, and refuses with [commit.editor] only when
    that server cannot answer. *)

val apply_batch : Research_environment.t -> token:string -> key:string -> (string * edit) list -> Graded_wire.Json.t
(** Apply a batch's members, each under its token, checked, refused and
    rechecked together as {!apply} is, and resumed as it is
    once any member has changed a file,
    in two phases:
    every pending destination is staged, and a file that cannot be staged
    refuses the batch with nothing replaced; then each destination is
    installed and its move source removed in order. A failure part-way
    refuses that file and leaves the later ones prepared, and the call
    fails with [commit.refused] (retryable), whose errors are the members'
    receipts, the earlier ones applied. The receipt of a batch applied whole
    lists the destinations replaced and sources removed. A fault other than a
    refusal is raised once the files already changed are recorded. *)

val replay : Research_environment.t -> token:string -> key:string -> unknown:exn -> Graded_wire.Json.t
(** The outcome of an application recorded on disk under the key for this
    token, as after a dropped connection or a restart. A key recorded for
    another token is refused with [commit.key_conflict]; a key never
    recorded raises [unknown]. *)
