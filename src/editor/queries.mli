(** Read-only editor queries over checked commands from one document version. *)
type t

val checked : Graded.Theory_loader.entry -> t

val document : Graded.Theory_document.checked -> t
(** The view of one checked document. *)

val classify_presentation : Graded.Theory_document.Presentation.t -> Graded.Lexer.token -> Source_features.token_type option
(** Classify a source token from publication data. Unlike a general editor
    view this needs neither proof observations nor intermediate command
    theories, and is intended for freezing highlighted documentation before
    releasing the final publication theory. *)

val prefix : Graded.Theory_document.prefix -> t
(** The failed command and its suffix contribute no declarations or facts. *)

type cursor = private { text : Document_text.t; source : Graded.Source.t; offset : int }
(** A position in one document snapshot, as a UTF-8 byte offset into its text.
    Protocol positions (line and UTF-16 column) become cursors only through
    {!cursor}, so a column can never stand in for a byte offset. *)

(** A view may answer for a cursor in a newer text of its document than the
    one it checked. Offsets before the first changed byte and after the last
    one map to the same text in the checked source; offsets inside the changed
    region take the context where the change begins. The name under the
    cursor is always read from the cursor's own text, and locations the view
    reports in its checked text are given in the cursor's text; those in the
    changed region, which no longer exist, are omitted. *)

val cursor : Document_text.t -> Graded.Source.position -> cursor
(** Convert a zero-based line and UTF-16 column; invalid positions raise
    [Invalid_argument]. *)

val at_offset : Document_text.t -> int -> cursor
(** A byte offset already on a character boundary of the source. *)

val goals : ?control:Graded.Search_control.t -> ?observation:int -> t -> cursor -> Query_result.proof_state
(** Observations of the proofs enclosing the cursor and, on a claim's
    statement, of the proof it opens, whose input state is observed over that
    statement. Without an index, the innermost observed range containing the
    cursor (a block, a claim, its statement or the tactic under the cursor) is
    its lexical context, and the latest observation within that context
    completed before the cursor is selected; with none completed, the
    context's input state is. Goals, context, completion, hover and proof
    tools share this selection. [observation], when given, is a
    zero-based index into the observation list this reply describes; it is
    meaningful only in this query snapshot, so clients pair it with a
    checking generation. [control], when supplied, governs deferred source
    observation replay and cancellation while awaiting another replay. *)

val context : ?control:Graded.Search_control.t -> t -> cursor -> Graded.Theory.t
(** Lexical theory of the selected proof observation, or the preceding command
    context when no structured observation applies. *)

val snapshot : ?control:Graded.Search_control.t -> t -> cursor -> Graded.Proof_check.snapshot option

val selected_snapshot : ?control:Graded.Search_control.t -> ?observation:int -> t -> cursor -> Graded.Proof_check.snapshot option
(** The observation with the given zero-based index at the cursor, or the
    position-selected one without an index. An index outside the list raises
    [Invalid_argument]. *)

val local_context : Graded.Proof_check.snapshot option ->
  Graded.Kernel.term list * (string * Graded.Kernel.thm list) list
(** Actual focused goal bindings, or a forward context's bindings when there is
    no goal. Groups fact members in source order and omits anonymous labels. *)

(** How terms are presented: as plain text, or, for an editor that highlights
    and links them, as text with its spans. See {!Query_result.span}. *)
type display = Plain | Annotated

val displayed_term : display -> ?fixed:Graded.Kernel.term list -> Graded.Theory.t -> Graded.Kernel.term -> Query_result.rendered
(** A term displayed in the theory's scope, with [fixed] variables kept free. *)

val rendered_goals : display -> Graded.Theory.t -> Graded.Tactics.goal list -> Query_result.goal list
(** Each goal's variables, assumptions, conclusion and grade. The open
    locale's facts, which every goal in it holds, are left out of the
    assumptions, and [locale_facts] gives their number. *)

(** Queries reading the proof context at the cursor ({!context}) take
    [control] as {!goals} does: it governs any replay of the proof's
    observations, and cancellation while awaiting another replay. *)

val hover : ?control:Graded.Search_control.t -> t -> cursor -> Query_result.hover option

val entity_markdown : ?cancelled:(unit -> bool) -> t -> Graded.Documentation.entity -> Query_result.entity_markdown option
(** A declaration as a hover presents it: its signature as Graded source and
    then its documentation, or [None] for a constant or fact the view does not
    know. Its code spans give each inline code span of the Markdown, in order,
    as a term of the view's theory, written as it is and annotated as goal
    terms are, or [None] where the span does not read as one or exceeds the work a reply may
    spend parsing them, which the text alone bounds. Spans are only parsed,
    never proved. [cancelled] is polled while they are parsed, and when it
    holds parsing raises {!Graded.Control_exception.Cancelled}. *)

val definition : ?control:Graded.Search_control.t -> t -> cursor -> Graded.Source.range list

val completion : ?control:Graded.Search_control.t -> t -> cursor -> Query_result.completion
(** Filter visible names by the identifier prefix before shortening, sorting
    or rendering them, and stop after the 500 items sent; [incomplete]
    reports a further match. Names bound by the cursor's proof context come
    first, then proof methods and fact transformations, then the theory's
    declarations, so a large theory never crowds out local names. Edits
    replace the whole identifier, including any namespace qualifier. *)

val symbols : t -> Graded.Source.t -> Query_result.symbol list
(** Checked facts and headings of a source in source order.
    Each item names its nearest enclosing heading as its container. Headings
    after a failed command are excluded, as are facts from imported sources.
    Given a newer text of the document than the one checked, the checked
    outline is located in it, leaving out what lies in the edited region. *)

val workspace_symbols : t list -> string -> Query_result.symbol list
(** The declarations of the checked documents, in document and source order,
    at most 500. Each word of the query
    must occur in the name, ignoring case; a word beginning [#] instead
    selects tagged declarations ({!Graded.Documentation.tag}): [#set] those
    with a tag of the set, [#set:key] those with that tag, and the start of
    either those whose tag begins so. With a tag word, each tagged block of
    documentation is listed once, by the declaration it is about. The
    container is the declaring theory followed by the tags of the
    declaration's documentation. *)

val syntax : ?control:Graded.Search_control.t -> t -> cursor -> Query_result.notation list
(** The notation declarations in scope at the cursor, each with its name,
    kind, source text and location, as a syntax listing. *)

(** What {!References} needs of a view. Ranges here are in the view's own
    checked text; {!current_location_in} carries them to a newer one. *)

val named : t -> cursor -> Graded.Documentation.entity option
(** The declaration that checking resolved the name or notation literal
    under the cursor to. [None] for a variable, and for a name no
    occurrence was recorded of, such as the one a declaration introduces. *)

val word_at : Document_text.t -> int -> (Graded.Ident.t * Graded.Source.range) option
(** The name at a byte offset, with any qualifier, and where it is written. *)

val uses : t -> (Graded.Documentation.entity * Graded.Source.range) list
(** Every occurrence naming a declaration, in command order. A range covers
    what was elaborated, so a type's includes its arguments. *)

val variable_occurrences : t -> Graded.Source.range list
(** Every occurrence resolved as a variable. *)

val commands : t -> (Graded.Theory_syntax.command * Graded.Theory_document.result) list
(** Each command that was checked, with its result. *)

val tokens : Graded.Source.range -> Graded.Lexer.token array
(** The theory lexer's tokens of a range, or those before a lexical error. *)

val theory : t -> Graded.Theory.t
(** The theory the checked commands leave. *)

val current_location_in : t -> Graded.Source.t -> Graded.Source.range -> Graded.Source.range option
(** A location of the view's checked text in a newer text of the document;
    [None] in the changed region. Locations in other sources are unaffected. *)

val entity_definition : t -> Graded.Documentation.entity -> Graded.Source.range list
(** Source locations of a declaration by canonical name: where it was
    written, or else where it was documented. *)

val documentation : t -> Graded.Documentation.entity -> string option
(** A declaration's documentation as hover Markdown. *)

val warnings : t -> Graded.Diagnostic.t list
(** Warnings about the checked commands, such as unresolved documentation references and OCaml compiler warnings, which checking
    survives, including those of the theory's own documentation. *)

val checked_source : t -> Graded.Source.t option
(** The source snapshot the view's commands were checked against. *)

val failed_variables : t -> Graded.Source.range list
(** Ranges, in source order, that elaboration of the failed command resolved
    as variables rather than constants; empty for a fully checked view. *)

val classify : t -> Graded.Source.t -> Graded.Lexer.token -> Source_features.token_type option
(** Resolved variable, type, function or constructor classification of the
    tokens of a source. Given a newer text of the document than the one
    checked, a token keeps the classification it had in the checked text,
    except in the edited region. *)

val rendered_context : display -> Graded.Theory.t -> Graded.Proof_check.context_snapshot -> Query_result.context
(** Shared presentation of scoped proof facts, assumptions and calculations.
    The open locale's facts are left out, and [locale_facts] gives their
    number. *)
