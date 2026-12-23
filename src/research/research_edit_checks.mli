(** The policy checks a source proposal passes before it is prepared: the
    failures it may introduce in a theory or an importer, the documentation
    warnings, hints and style advice of its text, and the structure and style
    a library requires of an edited file. {!Research_edits} prepares and
    applies proposals; the checks and the refusals they raise are here. *)

val own_failure :
  Graded.Theory_name.t ->
  ('a, 'b * Graded.Theory_document.prefix option) result -> ('b * Graded.Theory_document.prefix) option
(** The failure of a theory's check at a command of its own: only one in the
    theory's own prefix counts. *)

val already_failing :
  (Graded.Theory_name.t * ('a, Graded.Diagnostic.t * Graded.Theory_document.prefix option) result) list ->
  Graded.Theory_name.t -> Graded.Diagnostic.t -> Graded.Theory_document.prefix -> bool
(** Whether a failure is the one the theory already had in the earlier
    outcomes before the edit: the same message at a command of the same text. *)

val breaks : (Graded.Theory_name.t * Graded.Diagnostic.t * string) list -> Graded.Theory_name.t list -> exn
(** [breaks broken blocked] is the [commit.breaks] failure naming every
    theory an edit breaks, each with its diagnostic and why it counts, and the
    importers left unchecked beneath them; it is located at the first break.
    One wave of a large change thus shows its whole frontier. Raises
    [Invalid_argument] when nothing is broken. *)

val errors :
  (Graded.Theory_name.t * Graded.Theory_document.failure list) list ->
  (Graded.Theory_name.t * Graded.Diagnostic.t) list -> exn
(** The [commit.errors] failure listing every failure of the edited files,
    asked for in place of the first: each theory that failed of itself, checked
    past each failed command, and each one blocked beneath a failed import,
    named with the import's failure. *)

val survey :
  Research_environment.t ->
  (Graded.Theory_name.t * Graded.Theory_document.prefix * Graded.Diagnostic.t) list ->
  (Graded.Theory_name.t * Graded.Theory_document.failure list) list
(** Every edited theory that failed of itself, checked past each failure once
    the load has ended. Each theory is surveyed under an allowance of its own,
    the theories at once on as many processors as the load may use, and each
    reports how far it has come, so that a long survey is seen as one. The
    caller surveys too and waits for its helpers before it returns. *)

val documentation_failure : (Graded.Theory_name.t * Graded.Diagnostic.t) list -> exn
(** The [commit.documentation] failure for the documentation warnings the
    check of edited files reported, which a later documentation build would
    otherwise fail on. *)

val file_warnings :
  Graded.Source.t -> (Graded.Theory_loader.entry, 'a) result -> Graded.Diagnostic.t list
(** The warnings the check of an edited file reported in its new text. *)

val documentation_warnings :
  'a -> Graded.Source.t -> (Graded.Theory_loader.entry, 'b) result -> ('a * Graded.Diagnostic.t) list
(** The documentation warnings among {!file_warnings}, each with the name given. *)

val own_documentation_warnings : 'a -> (Graded.Theory_loader.entry, 'b) result -> Graded.Diagnostic.t list
(** The documentation warnings of a theory's own checked text, as it stands. *)

val new_documentation_warnings :
  before:Graded.Diagnostic.t list -> Graded.Diagnostic.t list -> Graded.Diagnostic.t list
(** The documentation warnings an edit gives an importer that it did not have
    before: its text is unchanged, so a warning it had stands at the same place
    with the same message. *)

val partial_documentation :
  Graded.Theory_document.checked -> ('a * Graded.Diagnostic.t) list ->
  ('a * Graded.Diagnostic.t) list * string list
(** A theory joined over only some of its imports resolves its documentation
    among those alone: a reference to a declaration it could not resolve may
    name one of an import left out. Such references are returned as unchecked
    instead of refusing the edit, beside the warnings that remain; a misspelt
    kind, an ambiguity and a link to a theory are judged as a full check
    judges them. *)

val hints : Graded.Source.t -> (Graded.Theory_loader.entry, 'a) result -> Graded.Diagnostic.t list
(** The hints of an edited file: the warnings a client presents as hints,
    advice that never refuses it. *)

val style_advice : original:string -> Graded.Source.t -> Graded.Diagnostic.t list
(** The style advice an edit introduces, each at its line of the new text:
    advice the original text has on a line of the same text is not the edit's.
    Like hints, it never refuses the edit. *)

val slow_advice : Graded.Theory_name.t -> Graded.Source.t -> (Graded.Theory_loader.entry, 'a * Graded.Theory_document.prefix option) result ->
  Graded_wire.Json.t list * Graded.Diagnostic.t list
(** What the check of an edited file measured as slow, as {!Research_slow}'s
    summary entries and the [performance.slow_proof] and
    [performance.slow_theory] hints that say where the time went and what to
    do ({!Graded.Slow_proof}), judged against the limits of the environment.
    A file whose commands were not run here, or that checked within the
    limits, has none. Like hints, it never refuses the edit. *)

val check_structure :
  root:string -> touched:string list -> removed:string list ->
  (Graded.Theory_name.t * (Graded.Theory_syntax.t, 'a) result) list -> unit
(** In a library, the edit keeps every directory's owner complete where it
    acts, which is found from headers alone, before any theory is checked.
    Refuses with [commit.structure]; a proposal that does not parse is refused
    by its check instead. *)

val check_style :
  root:string ->
  (Graded.Theory_name.t * (Graded.Source.t * bool * string * 'a * ('b * Graded.Source.t) option)) list -> unit
(** In a library, an edited file gains no style finding: each one the new text
    has and its original lacks refuses the batch with [commit.style], with the
    replacements that correct those the source determines applied after the
    edit. Findings the file already had never refuse it. *)
