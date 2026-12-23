(** Buffer queries between the language servers and the processes of one
    source root: which of some files have unsaved changes in an editor, and
    which documents it holds open. Their forms are fixed for good, so that a
    standalone service can apply edits safely beside an editor it cannot
    attach to, and read its buffers, whatever the build of either. The
    authority answers them at its endpoint ({!Research_socket.listen}) and
    every language server at a window socket of its own. *)

type buffer = { uri : string; version : int; text : string }
(** A document an editor holds open: its URI, the editor's version and the
    text of its buffer, saved or not. *)

val no_buffers : unit -> 'a
(** A process without buffers refuses the query for them, with
    {!Graded.Refusal.Refused}. *)

val answer_unsaved : (string list -> string list) -> Unix.file_descr -> Graded_wire.Json.t -> unit
(** [answer_unsaved unsaved fd query] answers the query [{"graded": "unsaved",
    "uris": [...]}] on [fd] with the same members, listing those URIs whose
    buffers differ from their files according to [unsaved], or refuses it with
    the reason; the connection then closes. *)

val answer_buffers : (unit -> buffer list) -> Unix.file_descr -> unit
(** Answer the query [{"graded": "buffers"}] on [fd] with
    [{"graded": "buffers", "buffers": [{uri, version, text}, ...]}], every
    buffer the editor holds open, or refuse it with the reason. *)

type buffers =
  | No_editor  (** No authority listens for the root. *)
  | Unsaved of string list  (** The URIs asked about whose buffers have unsaved changes; often none. *)
  | Unknown of string  (** An authority listens but did not answer, for this reason, as one built before the query would not. *)

val unsaved : ?editor:bool -> root:string -> string list -> buffers
(** Ask every language server for the root, whatever its build, which of
    these URIs have unsaved changes in its editor: the live authority at the
    editor endpoint, unless [editor] is false (default true), as when the
    asker is that authority, and every other process's window socket
    ({!open_window}), as a server in another window of the same folder,
    which waits for the endpoint, has. Each is given 10 s to answer. The
    answer is {!Unknown} if any of them does not answer, the URIs any
    reports otherwise, and {!No_editor} if none listens. A window socket no
    process listens at, left by a server that has ended, is not asked, and
    is removed once its process is gone. *)

val open_buffers : ?editor:bool -> root:string -> unit -> buffer list * string list
(** Ask every language server for the root, whatever its build, which
    documents its editor holds open, as {!unsaved} asks, with [editor] as
    there: the buffers, a document open in several editors taken from the
    first to answer, and why each server that gave none did not. Each is
    given 10 s to answer. *)

val editors : root:string -> bool
(** Whether a language server of another process, of any build, holds a
    window socket for the root ({!open_window}). *)

type window
(** A language server's own socket answering buffer queries, which it
    holds whether or not it holds the editor endpoint. *)

val open_window : ?buffers:(unit -> buffer list) -> root:string -> unsaved:(string list -> string list) -> unit -> window
(** Answer buffer queries at this process's window socket for the root, in
    the private socket directory, as the editor endpoint answers them, with
    [unsaved uris]: those of the URIs whose buffers differ from their files,
    and with [buffers ()] for the documents open.
    They are answered on a domain of the window's own, so that a server busy
    in its own loop still answers within the asker's wait of 10 s;
    [unsaved] and [buffers] must therefore be safe to call from another
    domain, as the editor endpoint's are. *)

val close_window : window -> unit
(** Remove the socket, stop answering and join the window's domain, within
    a fifth of a second unless a query is being answered. Idempotent. *)
