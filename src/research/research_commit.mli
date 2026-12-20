(** Proposed source files: composing their text, atomically replacing an
    individual destination, and removing a checked source. Batch coordination
    belongs to the caller: these operations do not provide an atomic
    transaction across several files or between a move's destination install
    and source removal. Source publication does not stage files or create Git
    commits. *)

val apply_replacements : string -> (string * string) list -> string
(** Apply each replacement [(old, new)], in order, to the text; every [old]
    must occur exactly once in the text as it stands at that point. Raises
    {!Tool_failure.Failed} with [argument.invalid] for an empty [old], and with
    [commit.replacement], naming the replacement's index, when it is missing
    or ambiguous. *)

val replacements : string -> string -> (string * string) list
(** Replacements that {!apply_replacements} applies to the first text to
    make the second: each replaces a run of changed lines, with as many
    unchanged lines around it as make its [old] occur once where it is
    applied. A nonempty first text has a nonempty [old] in each. *)

type embedded =
  | Verified  (** Every embedded OCaml command of the second text is carried over from the first. *)
  | Unverified
      (** The second text has a changed tail that does not parse, so its embedded OCaml cannot be compared. *)

val no_new_ml : Graded.Source.t -> Graded.Source.t -> embedded
(** Refuse [commit.embedded_ml] when the second text has more occurrences of
    an [ML] or method block in a scope than the first. New, modified or
    re-scoped embedded OCaml is never proposed through research. A changed
    tail that does not parse prevents the comparison and is reported as
    {!Unverified}, not refused, so that the caller can first report the syntax
    diagnostic that explains it; it must then refuse the text, with that
    diagnostic or with {!unverified_failure}. *)

val unverified_failure : unit -> 'a
(** Refuse [commit.embedded_ml] for an {!Unverified} text whose syntax
    failure cannot be reported. *)

val changed_end : string -> string -> int
(** The offset in the second text just past its last byte that differs from
    the first, comparing from the ends. *)

type staged
(** A file's new text, written durably to a temporary file beside its
    destination, in directories created for it beneath the root as needed. *)

val stage : Workspace.t -> uri:string -> existed:bool -> string -> staged
(** Stage the text for the file at [uri]. A replaced file keeps its
    permissions; a new one is created 0644 as the umask allows. On failure
    nothing staged remains. *)

val install : Workspace.t -> staged -> before:string option -> after_install:(unit -> unit) -> unit
(** Rename the staged file into place, provided the destination's text is
    still [before] (or, for [None], that there is still no destination), call
    [after_install], and synchronise the directories involved. If an error
    occurs after the callback, the installed file still needs synchronising. *)

val sync_install : staged -> unit
(** Retry synchronising the directories after an installed rename. *)

val remove : Workspace.t -> uri:string -> before:string -> after_remove:(unit -> unit) -> unit
(** Remove the source at [uri], provided its text is still [before], and
    call [after_remove] after unlinking it, then synchronise its directory.
    Raises [commit.source_changed] when the source differs or has disappeared.
    An exception after [after_remove] means the source is absent but its
    directory still needs synchronising. *)

val sync_removal : uri:string -> unit
(** Synchronise the directory from which [uri] was already removed. *)

val discard : staged -> unit
(** Remove the temporary file and whichever of its new directories are left
    empty. *)

val validate_record : key:string -> token:string -> (string * string option) list -> unit
(** Refuse before publication if a receipt for all the supplied writes and
    removals would exceed the durable record's size limit. *)

val record : Workspace.t -> key:string -> token:string -> status:string -> (string * string option) list -> unit
(** Durably record, in the workspace's {!Workspace.state_directory}
    [commits], that applying [token] with idempotency [key] reached [status]
    and wrote each [(uri, Some text)] or removed each [(uri, None)], which
    binds [key] to [token]; periodically
    {!collect} the records past their retention, at most once per five minutes
    for a root. Called by an application
    that has replaced a file, within {!with_application}. Recording failures
    propagate even when files were already changed. *)

val clear_record : Workspace.t -> key:string -> unit
(** Remove and synchronise an intent after an attempt changed no files. *)

val with_application : ?poll:(unit -> unit) -> Workspace.t -> key:string -> token:string -> (unit -> 'a) -> 'a
(** Run an application holding the workspace's commit lock, the lock file
    [commit.lock] in its {!Workspace.state_directory} [locks], that every application to the
    physical workspace holds, from any domain of any process, while it checks,
    stages, installs and records its files: no two applications interleave,
    and none finds its destinations changed by another between checking and
    installing them. While another application holds the lock, the caller
    waits, calling [poll] every few milliseconds, so that an exception it
    raises, such as a cancellation, abandons the wait having done nothing.
    The applications of one process take the lock in the order they began
    to wait for it, so that a long application, such as one rechecking a
    stale token, delays the later ones without reordering them; those of
    different processes contend for the lock file without that order.
    Holding the lock, it first {!sweep}s the staged copies interrupted
    applications left, at most once per five minutes for a root.
    Refuses with {!Tool_failure.Failed} [commit.key_conflict] when a
    recorded application bound [key] to another token. The key is bound only by {!record}, once the
    application has written its intent. An ordinary attempt that changes no
    file removes the intent and leaves the key free; a crash can leave an
    [in_progress] intent whose outcome must be treated as indeterminate. *)

val retention : float
(** How long an application's record is kept: 30 days, in seconds. A retry
    after that is answered as for a key never used. *)

val collect : ?now:float -> Workspace.t -> int
(** Remove every file in the workspace's {!Workspace.state_directory}
    [commits] last modified more than {!retention} before [now] (by default,
    the current time): the records of old applications, and anything an
    interrupted write left there. Returns the number of files removed. *)

val sweep : Workspace.t -> int
(** Remove every staged copy beneath the workspace's root, a regular file
    named [.graded-*.tmp] that an application interrupted between staging
    and installing a file, as by a crash, left beside its destination.
    Returns the number removed. Since every application stages its files
    holding the commit lock, it is called only within {!with_application},
    which calls it before its action at most once per five minutes for a
    root. Directories created for a destination are not removed, since an
    empty directory may be wanted. *)

val recorded : Workspace.t -> key:string ->
  (string * string * Graded_wire.Json.t list) option
(** The token, status and files an application recorded under [key], each
    written file with whether its text is unchanged and each removed file
    with whether it remains absent. An [in_progress] intent records only that
    the application may have begun; its files do not claim they were changed. *)
