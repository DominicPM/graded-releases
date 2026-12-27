(** The requests the language server answers once it is running, each with the
    type of its parameters and of its reply. A request is found from its method
    name before its parameters are read, because a document the server holds
    without checking answers without reading them. *)

open Graded
open Graded_wire

type position = { uri : string; position : Source.position }
(** A position in an open document, in the protocol's UTF-16 coordinates. *)

type entity = { uri : string; kind : string; name : string }
(** A declaration a client names by kind and canonical name, read from the
    view of an open document. *)

type search = {
  location : position;
  generation : int;
  version : int;
  arguments : Json.t;  (** The whole request, which the proof tools read. *)
}

type checking_action =
  | Pause  (** Stop scheduling the document's checks. *)
  | Resume  (** Schedule it again, checking it afresh. *)
  | Recheck  (** Check it afresh, paused or not. *)

type checking = { uri : string; action : checking_action }

type goals = {
  location : position;
  observation : int option;
  expected_generation : int option;
  background : bool;  (** Whether the reply leaves the active document as it is. *)
}

type references = { location : position; include_declaration : bool }

type rename = { location : position; new_name : string }

type (_, _) t =
  | Hover : (position, Query_result.hover option) t
  | Definition : (position, Source.range list) t
  | References : (references, Source.range list) t
  | DocumentHighlight : (position, References.site list) t
  | PrepareRename : (position, Source.range * string) t
  | Rename : (rename, Json.t) t
  | Completion : (position, Query_result.completion) t
  | ResolveCompletion : (Json.t, Json.t) t
  | DocumentSymbols : (string, Query_result.symbol list) t
  | WorkspaceSymbols : (string, Query_result.symbol list) t
  | FoldingRange : (string, Json.t) t
  | SemanticTokens : (string, Json.t) t
  | CodeAction : (Json.t, Json.t) t
  | Syntax : (position, Query_result.notation list) t
  | EntityDefinition : (entity, Source.range list) t
  | EntityDocumentation : (entity, Query_result.entity_markdown option) t
  | Search : (search, Json.t) t
  | Checking : (checking, unit) t
      (** A document's new state is published as its status, not in the reply. *)
  | Check : (string list, (string * string) list) t
      (** The reply names each theory refused, with why; what is queued is
          counted by [graded/checks] and reported by [graded/theories]. *)
  | CheckCancel : (unit, unit) t
  | Ping : (unit, unit) t
      (** Answered at once by the protocol loop, so that a client can tell the
          server still answers without asking it for any work. *)
  | Goals : (goals, Goals_reply.t) t

type request = Request : ('parameters, 'reply) t -> request

val of_method : string -> request option
(** The request a method names, if the server supports it. [initialize] and
    [shutdown] are not among them: they change the server's lifecycle and are
    answered before any request is. *)

val replays : ('parameters, 'reply) t -> bool
(** Whether the request replays proofs or reads many documents, and changes
    nothing in the session but, for the proof state, the document in view:
    such a request is answered on a domain of its own, over the session as it
    stood when the request arrived, so that edits are received meanwhile. *)

val decode : ('parameters, 'reply) t -> Json.t -> 'parameters
(** Read a request's parameters. A value of the wrong shape raises
    {!Json.Schema}. *)

val encode : ('parameters, 'reply) t -> 'reply -> Json.t
(** Write a request's reply. *)
