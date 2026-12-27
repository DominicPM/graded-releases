(** The notifications by which a server reports checking beside the
    language server protocol, [graded/status], [graded/progress],
    [graded/theories] and [graded/checks], as typed values, and their one
    encoding. docs/editor-protocol.md describes them and the schema
    editors/vscode/media/protocol.json gives their shapes; the states they
    carry are {!Checking_state}'s. *)

type imports = { checked : int; total : int; current : Graded.Theory_name.t list }
(** How far a running check has loaded the theories its document imports,
    directly or not: [checked] of [total] have checked or been taken from the
    cache, and the [current] ones are being checked, or awaited from another
    load checking them, earliest begun first. A status names the first three
    and counts the rest. *)

type discovery = { read : int; found : int; latest : Graded.Theory_name.t }
(** How far a running check has discovered the theories its document
    imports, before it knows them all: it has read [read] of the [found]
    theories named so far, [latest] last; see
    {!Graded.Theory_loader.Discovering}. *)

type loading = Discovering of discovery | Importing of imports
(** How far a running check has loaded its document's imports: discovering
    them, then importing them once all are known. *)

(** Why a [failed] document was never checked: the server [Held] it open
    without checking it, as when it has no theory name, or its check
    [Crashed] on an unexpected exception or an exhausted resource. The
    diagnostic's message explains it. *)
type reason = Held of Graded.Diagnostic.t | Crashed of Graded.Diagnostic.t

type status = {
  source : Graded.Source.t;  (** The document, at the version the status describes. *)
  generation : int;
  state : Checking_state.document;
  reason : reason option;
  queued_behind : string option;  (** The URI of the document whose check a [pending] one waits behind. *)
  loading : loading option;  (** How far the check the document awaits has loaded its imports. *)
}
(** A document's [graded/status]. *)

type progress = {
  source : Graded.Source.t;
  generation : int;
  commands : (Graded.Source.range * Checking_state.command) list;  (** Each command's state, in source order. *)
}
(** A document's [graded/progress]. *)

(** A theory's state in [graded/theories]. *)
type standing =
  | Decided of Checking_state.document
      (** An open document's state, or a retained outcome's verdict. *)
  | Outdated of { verdict : Checking_state.verdict; changed : string option }
      (** A retained outcome that no longer describes its theory, with the
          URI of the import whose change outdated it, unless its own file
          changed. *)
  | Unchecked  (** A theory the server no longer knows. *)

type theory = { state : standing; imports : string list }
(** What [graded/theories] says of a theory: its state and the URIs of the
    imports it was checked with. *)

type t =
  | Status of status
  | Progress of progress
  | Theories of { generation : int; theories : (string * theory) list }
      (** The theories, by URI, whose state has changed. *)
  | Checks of { finished : int; total : int }
      (** How many of the closed theories asked for have been checked. *)

val encode : t -> Graded_wire.Json.t
(** The JSON-RPC notification, its fields in the order the schema lists them.
    A reason's message is presented by {!Lsp_json.sentence}. *)
