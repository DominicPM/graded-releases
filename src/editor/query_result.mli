(** What the editor queries answer, as typed values, and the JSON each is sent
    as. {!Queries} decides what is true at a position; this module alone decides
    how an answer is written on the wire. *)

open Graded

type span = {
  start : int;  (** In UTF-16 code units into the displayed text. *)
  stop : int;
  token : string;  (** The semantic token type the editor colours source text with. *)
  entity : (string * string) option;  (** The kind and canonical name it refers to. *)
  expansion : string option;  (** What an applied alias expands to. *)
  variable_type : string option;  (** A variable's type, where its name determines one. *)
}

(** A term or type as a client displays it. *)
type rendered =
  | Plain_text of string
  | Spanned of { text : string; spans : span list }

type variable = { name : string; ty : rendered }
type theorem = { proposition : rendered; grade : World.t; hypotheses : rendered list }
type assumption = { name : string; proposition : rendered; grade : World.t }

type goal = {
  variables : variable list;
  assumptions : assumption list;
  locale_facts : int;  (** How many assumptions, held by the open locale, are left out. *)
  conclusion : rendered;
  bound : World.t;
}

type context = {
  goal_free : bool;
  variables : variable list;
  local_parameters : variable list;
  facts : (string * theorem list) list;
  locale_facts : int;
  current : theorem list;
  chained : theorem list;
  calculation_kind : string;
  calculation : theorem list;
  cases : string option list;
  deferred_goals : int list;  (** Zero-based indices of the deferred goals. *)
  abbreviations : (string * rendered) list;
  enclosing_claim : rendered option;
}

type observation = { id : int; range : Source.range; phase : string; focused : bool; goal_count : int }

(** The proof state selected at a position. *)
type proof_state =
  | Unobserved  (** No proof covers the position. *)
  | Observed of {
      range : Source.range;
      proof_range : Source.range;
      index : int;  (** The selected member of [observations]. *)
      phase : string;
      focused : bool;
      observations : observation list;
      trace_truncated : bool;
      goals : goal list;
      context : context option;
      theorem_grade : World.t option;  (** Present once the proof is finalised. *)
    }

type hover = { value : string; range : Source.range }

type completion_data = { uri : string; kind : string; name : string }
(** What a client sends back to resolve a completion item's documentation. *)

type completion_item = {
  label : string;
  kind : int;  (** LSP CompletionItemKind. *)
  detail : string;
  documentation : string option;  (** Already Markdown. *)
  data : completion_data option;
  range : Source.range;
}

type completion = { incomplete : bool; items : completion_item list }

type symbol = { name : string; kind : int; location : Source.range; container : string option }
(** An LSP SymbolInformation; [kind] is its SymbolKind. *)

type site = {
  range : Source.range;  (** The name as written, with its qualifier, or a notation's literal. *)
  introduces : bool;  (** The declaration itself, rather than a use of it. *)
}
(** A place a declaration is named. *)

type notation = { name : string; kind : string; text : string; location : Source.range option }

type entity_markdown = { value : string; code_spans : rendered option list }
(** A declaration's Markdown, and each inline code span read as a term, or
    [None] where it does not read as one. *)

val rendered_json : rendered -> Graded_wire.Json.t
val grade_json : World.t -> Graded_wire.Json.t
val goals_json : goal list -> Graded_wire.Json.t
val context_json : context -> Graded_wire.Json.t

val proof_state_fields : proof_state -> (string * Graded_wire.Json.t) list
(** The fields by which a [graded/goals] reply ({!Goals_reply}) describes the
    proof state, in the order its schema lists them. *)

val locations_json : Source.range list -> Graded_wire.Json.t
val highlights_json : site list -> Graded_wire.Json.t
(** LSP DocumentHighlights: a declaration as a write, a use as a read. *)

val renamed_range_json : Source.range * string -> Graded_wire.Json.t
(** What a new name would replace, and the text now there. *)

val hover_json : hover option -> Graded_wire.Json.t
val completion_json : completion -> Graded_wire.Json.t
val symbols_json : symbol list -> Graded_wire.Json.t
val notations_json : notation list -> Graded_wire.Json.t
val entity_markdown_json : entity_markdown option -> Graded_wire.Json.t

val documentation_json : string option -> Graded_wire.Json.t
(** LSP MarkupContent of a declaration's Markdown, or [null]. *)
