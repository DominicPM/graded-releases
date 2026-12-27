(** The reply to a [graded/goals] request, as a typed value, and its one
    encoding. docs/editor-protocol.md describes it and the schema
    editors/vscode/media/protocol.json gives its shape under [results]; the
    states it carries are {!Checking_state}'s. *)

(** What the reply says of the proof at the requested position. *)
type proof =
  | Unavailable  (** No proof state is offered: the document is not checked far enough to read one. *)
  | Selected of Query_result.proof_state  (** The proof state the position selects, if any proof covers it. *)

type t = {
  source : Graded.Source.t;  (** The document, at the version the reply describes. *)
  generation : int;
  state : Checking_state.document;
  diagnostic : Graded.Diagnostic.t option;  (** Why the document failed, when it did. *)
  message : string option;
      (** An explanation for the reader, which replaces the one a position no
          proof covers has. *)
  proof : proof;
}

val encode : t -> Graded_wire.Json.t
(** The reply, its fields in the order the schema lists them. A position no
    proof covers is explained as such unless [message] says otherwise; an
    unavailable proof state has no goals and no observations. *)
