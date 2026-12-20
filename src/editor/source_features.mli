(** Syntax-only editor affordances remain available while a proof is unfinished.
    They carry no claim that a declaration or proof has been checked. *)

val folding : Document_text.t -> Graded_wire.Json.t
(** Folds for commands, proofs and their blocks, [locale], [context] and
    [namespace] blocks, and headings. A heading folds to the last command
    before the next heading of its level or higher, or before the end of the
    block containing it, so folds nest as the document outline does. Text the
    command parser cannot reach is recovered lexically; proof-local commands
    and bundle bodies never open or close theory structure. *)

type token_type =
  | Keyword
  | Type  (** A type constructor, class or type variable. *)
  | Variable
  | String
  | Comment  (** Documentation. *)
  | Function  (** A constant, or a proof method. *)
  | Enum_member  (** A datatype constructor. *)
  | Operator  (** A notation's literal. *)
  | Decorator  (** A pragma, as [#\[allow(missing_documentation)\]]. *)
(** The semantic token types the server reports. *)

val token_type_name : token_type -> string
(** The name the protocol's legend gives the type, such as [enumMember]. *)

val legend : Graded_wire.Json.t
(** The [SemanticTokensLegend] of every token type, in the order whose
    indices {!semantic_tokens} reports, and no modifiers. *)

val classified : ?classify:(Graded.Lexer.token -> token_type option) -> Document_text.t ->
  (Graded.Lexer.token * token_type option) array
(** Every token of the text, in order, with the type it is shown with. Words the language takes only in
    one position are keywords exactly where the parsed document has them
    there: [as] and [public] in an import, [relation] after
    [termination], and [arbitrary:], [rule:] and [taking] in an [induct]
    call; a pragma's tokens are decorators where the parsed document reads
    one, before its header or a command, and where [classify] says so,
    before a member. Otherwise [classify] takes precedence over the lexical
    classification of keywords, type variables, strings, documentation and
    proof methods. Embedded OCaml and heading titles are not re-lexed. *)

val semantic_tokens : ?classify:(Graded.Lexer.token -> token_type option) -> Document_text.t -> Graded_wire.Json.t
(** The {!classified} tokens that have a type and lie on one line, relative
    to {!legend}. *)
