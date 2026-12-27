(** Proposed source files: composing their text, atomically replacing an
    individual destination, and removing a checked source. Batch coordination
    belongs to the caller: these operations do not provide an atomic
    transaction across several files or between a move's destination install
    and source removal. Source publication does not stage files or create Git
    commits. *)

(** Why an operation refuses a proposal or an application. *)
type refusal =
  | Empty_old of int  (** The replacement of this index has an empty [old]. *)
  | Missing_old of int  (** The [old] of the replacement of this index does not occur. *)
  | Ambiguous_old of {index : int; occurrences : int}
      (** The [old] of the replacement of this index occurs this many times. *)
  | Replacement_too_large  (** A replacement makes a text beyond the source limit. *)
  | New_embedded_ml  (** The proposal has new, modified or re-scoped embedded OCaml. *)
  | Unverified_embedded_ml
      (** The proposal's embedded OCaml cannot be compared, and the syntax failure hiding it cannot be reported. *)
  | Destination_changed  (** The destination is not the text the application expected. *)
  | Source_changed  (** The source an application removes is not the text it expected. *)
  | Key_conflict  (** The idempotency key was already used to apply another edit. *)
  | Record_too_large  (** The application's record would exceed its size limit. *)

exception Refused of refusal
(** An operation of this module refused, for this reason. The research tools
    report it as a failed call, by the code its caller gives it. *)

val describe : refusal -> string
(** The refusal, as a sentence fragment a failed call reports. *)

val apply_replacements : string -> (string * string) list -> string
(** Apply each replacement [(old, new)], in order, to the text; every [old]
    must occur exactly once in the text as it stands at that point. Raises
    {!Refused} with {!Empty_old}, {!Missing_old} or {!Ambiguous_old}, naming
    the replacement's index, and with {!Replacement_too_large}. *)

val replacements : string -> string -> (string * string) list
(** Replacements that {!apply_replacements} applies to the first text to
    make the second: each replaces a run of changed lines, with as many
    unchanged lines around it as make its [old] occur once where it is
    applied. A nonempty first text has a nonempty [old] in each. The runs
    are those of a shortest line comparison, unless the texts differ in more
    than a thousand lines between their common first and last lines, which
    are then one run. *)

type embedded =
  | Verified  (** Every embedded OCaml command of the second text is carried over from the first. *)
  | Unverified
      (** The second text has a changed tail that does not parse, so its embedded OCaml cannot be compared. *)

val no_new_ml : Graded.Source.t -> Graded.Source.t -> embedded
(** Refuse with {!New_embedded_ml} when the second text has more occurrences of
    an [ML] or method block in a scope than the first. New, modified or
    re-scoped embedded OCaml is never proposed through research. A changed
    tail that does not parse prevents the comparison and is reported as
    {!Unverified}, not refused, so that the caller can first report the syntax
    diagnostic that explains it; it must then refuse the text, with that
    diagnostic or with {!Unverified_embedded_ml}. *)

val changed_end : string -> string -> int
(** The offset in the second text just past its last byte that differs from
    the first, comparing from the ends. *)

val changed_lines : string -> string -> bool array
(** [changed_lines before after] marks each line of [after], indexed from
    zero, that the line comparison {!replacements} makes inserts: a line
    added or rewritten, and not one carried over unchanged. A line merely
    next to one removed is unchanged. *)

type staged
(** A file's new text, written durably to a temporary file beside its
    destination, in directories created for it beneath the root as needed. *)

val stage : Workspace.t -> uri:string -> existed:bool -> string -> staged
(** Stage the text for the file at [uri]. A replaced file keeps its
    permissions; a new one is created 0644 as the umask allows. On failure
    nothing staged remains. *)

val install : staged -> before:string option -> after_install:(unit -> unit) -> unit
(** Rename the staged file into place, provided the destination's text is
    still [before] (or, for [None], that there is still no destination), call
    [after_install], and synchronise the directories involved. A new file is
    installed by a hard link, so that an entry appearing at its destination
    after that check, as a save that takes no commit lock makes, refuses it
    with {!Destination_changed} instead of being replaced; a file
    system without hard links falls back to the rename. If an error occurs
    after the callback, the installed file still needs synchronising. *)

val sync_install : staged -> unit
(** Retry synchronising the directories after an installed rename. *)

val remove : uri:string -> before:string -> after_remove:(unit -> unit) -> unit
(** Remove the source at [uri], provided its text is still [before], and
    call [after_remove] after unlinking it, then synchronise its directory.
    Raises {!Refused} with {!Source_changed} when the source differs or has disappeared.
    An exception after [after_remove] means the source is absent but its
    directory still needs synchronising. *)

val sync_removal : uri:string -> unit
(** Synchronise the directory from which [uri] was already removed. *)

val remove_empty_directories : Workspace.t -> uris:string list -> string list
(** After an application has written and removed all its files, remove the
    directories that the removal of the files at [uris] left empty, by
    {!Workspace.remove_empty_parents}: never a library's root, anything
    above the written root that holds the file, anything in a library only
    read, or a directory holding any entry, so one that a destination of the
    same application occupies remains. The directory left holding each
    removed one is synchronised. Returns the [file:] URIs of the directories
    removed. A retry is harmless: it removes only what is still empty. *)

val discard : staged -> unit
(** Remove the temporary file and whichever of its new directories are left
    empty. *)

val validate_record : key:string -> token:string -> (string * string option * string option) list -> unit
(** Refuse with {!Record_too_large} before publication if the intent
    ({!record_intent}) of all the supplied writes and removals, the largest
    record an application makes, would exceed the durable record's size
    limit. *)

val record : Workspace.t -> key:string -> token:string -> status:string -> (string * string option) list -> unit
(** Durably record, in the workspace's {!Workspace.state_directory}
    [commits], that applying [token] with idempotency [key] reached [status]
    and wrote each [(uri, Some text)] or removed each [(uri, None)], which
    binds [key] to [token]; periodically
    {!collect} the records past their retention, at most once per five minutes
    for a root. Called by an application
    that has replaced a file, within {!with_application}. Recording failures
    propagate even when files were already changed. *)

val record_intent : Workspace.t -> key:string -> token:string -> (string * string option * string option) list -> unit
(** {!record} the [in_progress] intent of an application about to change
    files, each [(uri, before, after)] by its text before and after the
    change, [None] for an absent file, so that the outcome of an
    application interrupted before its end was recorded can be read from
    the files ({!recorded}). *)

val settle : Workspace.t -> key:string -> status:string -> unit
(** Replace an [in_progress] intent under [key] with the record of an
    application that reached [status] and changed the files that are now at
    their intended text. Called within {!with_application}, once
    {!recorded} has found every file of the intent applied or not. *)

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
    Refuses with {!Key_conflict} when a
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
    The roots of the other libraries written with it are swept too
    ({!Workspace.writable_libraries}). Returns the number removed. Since
    every application stages its files
    holding the commit lock, it is called only within {!with_application},
    which calls it before its action at most once per five minutes for a
    root. Directories created for a destination are not removed, since an
    empty directory may be wanted. *)

val recorded : Workspace.t -> key:string ->
  (string * string * Graded_wire.Json.t list) option
(** The token, status and files an application recorded under [key], each
    written file with whether its text is unchanged and each removed file
    with whether it remains absent. Each file of an [in_progress] intent, an
    application that may have begun and whose end was never recorded, has
    the [status] its current content shows: [applied] when it holds the
    intended text, or is absent where the application removes it;
    [not_applied] when it holds the text it had before, or is absent where
    it was; and [unknown] otherwise, as when it changed since, or when it is
    not a regular file, which is never opened. *)
