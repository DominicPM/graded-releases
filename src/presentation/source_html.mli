(** Graded text as highlighted, linked HTML: a theory's source, or a type or
    statement as the printer displays it. Highlighting follows the classes
    the editor colours tokens with; links follow the declarations checking
    resolved, so a name links to what it denotes where it is written, not to
    whatever its spelling would denote elsewhere. *)

type link = { start : int; stop : int; expansion : string option; entity : Graded.Documentation.entity }
(** A declaration named by the text from byte [start] to byte [stop]. *)

type t

val prepare : string -> (Graded.Lexer.token * Graded_editor.Source_features.token_type option) array -> link list -> t
(** The text with its tokens, in order, and the classes they are shown with.
    A link must begin at a token's start and end at a token's end. Of
    overlapping links the shortest wins, and a text two different
    declarations claim is not linked. *)

val occurrence_links : ?alias_expansion:(string -> Graded.Kernel.simple_type list -> string option) -> type_entity:(string -> Graded.Documentation.entity option) -> Graded.Lexer.token array ->
  Graded.Parser.occurrence list -> link list
(** Links for the constants, types, notation literals and facts among the
    occurrences checking recorded in text with these tokens. A type
    constructor links its name, not the type it heads; [type_entity] chooses
    between a class and a type of the same name. *)

val display : ?alias_expansion:(string -> Graded.Kernel.simple_type list -> string option) -> type_entity:(string -> Graded.Documentation.entity option) -> constructor:(string -> bool) ->
  string * Graded.Parser.occurrence list -> t
(** A display the printer produced, classified and linked by its
    occurrences; [constructor] tells datatype constructors from other
    constants. Raise {!Publication_error.Failed} for a display that does not
    lex, which the printer never produces, rather than leave it
    unhighlighted. *)

val tokens : t -> Graded.Lexer.token array

val first_token : t -> int -> int
(** The index in {!tokens} of the first token at or after a byte offset, or
    the number of tokens if there is none, found by binary search. *)

val add : Html.buffer -> t -> Documentation_html.linker -> int -> int -> unit
(** [add buffer prepared linker first last] appends the text from byte
    [first] to byte [last]; a token running over either end is cut there,
    keeping its class. Tokens are wrapped in spans of their class, linked
    declarations in [<a class="ref">], or in [<span class="ref">] where
    they are not written in any page, and text between tokens, which is a
    comment where it is not blank, is kept as written. Text is escaped
    straight into the buffer. *)

val render : t -> Documentation_html.linker -> int -> int -> Html.t
(** {!add} into a string of its own. *)

val all : t -> Documentation_html.linker -> Html.t
(** The whole text. *)

val line_spans : t -> (int * int) array
(** The byte ranges of the text's lines, without line endings, and no empty
    line after a final line ending. Rendered with {!add}, a token running
    over several lines is shown on each, in its own class and with any link
    of its own, and a link of several tokens is linked only on the line
    where it begins. *)
