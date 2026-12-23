(** Located tokens shared by theory commands and mathematical syntax.
    [//] comments end at the newline; [/* ... */] comments nest. A line
    comment of exactly three slashes, [///], is documentation: its token
    retains the rest of the line, excluding the slashes and the line ending.
    Four or more slashes begin an ordinary comment. Neither strings nor
    embedded OCaml reinterpret either. *)
type kind =
  | Name of string
  | Type_variable of string
      (** A lowercase Greek letter other than [λ], as [α], followed by apostrophes,
          subscript digits or combining marks, as [α₁] or [θ̂]. *)
  | Numeral of string
      (** A run of decimal digits, as [42] or [007]; or a hexadecimal,
          binary or octal literal, [0xFF], [0b1010] or [0o17] (with [X], [B]
          or [O] as well), whose text is its value in decimal, as [255],
          [10] and [15], and without leading zeros, so that [0x0] and [0x1]
          are the numerals [0] and [1]. *)
  | Symbol of string
  | String of string
      (** A double-quoted literal, decoded. An escape is a backslash
          followed by a backslash, a double or single quote, [n] (a line
          feed), [t] (a tab) or [u{h}], where [h] is one to six hexadecimal
          digits denoting a Unicode scalar value, so the decoded text is
          valid UTF-8. Any other escape is an error located at the escape. *)
  | Character of Uchar.t
      (** A single-quoted literal of exactly one character, written as
          itself or as one of the escapes of a string, decoded, as ['a'] and
          ['\''] are. An apostrophe that continues a name, as in [x'], is
          part of the name. *)
  | Heading_title of string
  | ML_block of Source.range
  | Documentation of Source.range

type token = { kind : kind; range : Source.range }

val name_text : kind -> string option
(** The text of a {!Name}. *)

val string_text : kind -> string option
(** The decoded text of a {!String}. *)

val character_value : kind -> Uchar.t option
(** The character of a {!Character}. *)

val type_variable_text : kind -> string option
(** The text of a {!Type_variable}. *)

val numeral_text : kind -> string option
(** The text of a {!Numeral}. *)

val symbol_text : kind -> string option
(** The text of a {!Symbol}. *)

val heading_title_text : kind -> string option
(** The text of a {!Heading_title}. *)

val ml_block_range : kind -> Source.range option
(** The extent of an {!ML_block}. *)

val is_documentation : kind -> bool
(** Whether a token is a [///] documentation comment. *)

val documentation_range : kind -> Source.range option
(** The extent of the text of a {!Documentation} comment. *)

val is_literal_text : kind -> bool
(** Whether a token is literal text: a string, a character or an embedded
    OCaml block, whose contents are not Graded source. *)

exception Error of Diagnostic.t

val stray_documentation : string
(** What is said of a [///] comment where nothing follows for it to
    document, wherever that is found. *)

val command_tokens : int
(** The most tokens {!scan} reads by default: 100000, the most one command
    or term may have.  The bound protects the costlier work that follows
    reading, such as parsing, against pathological input; the parser's
    allowances grow with an input's tokens up to this many, so an
    unambiguous term the lexer reads is parsed. *)

val radix_numeral_digits : int
(** The most significant digits, after any leading zeros, of a [0x], [0b]
    or [0o] literal: 4096, enough for 16384 bits. A literal is converted to decimal digit by digit, in time
    quadratic in its length, which {!command_tokens} does not bound, as it
    counts a literal once; a longer one is refused as [lex.numeral] where it
    is read. *)

type symbols
(** Symbol spellings prepared for longest-match lexing. Preparing them sorts
    every spelling, so a notation prepares its spellings once and keeps them
    with it ({!Math_syntax.lexicon}), and every scan with that notation
    shares them. *)

val symbols : string list -> symbols
(** Prepare spellings; duplicates are harmless. Raises [Invalid_argument]
    for an empty spelling. *)

val no_symbols : symbols
(** No declared spellings: every punctuation character is a symbol of its
    own. *)

val scan : ?headings:bool -> ?embedded_ml:bool -> ?documentation:bool -> ?symbols:symbols -> ?max_tokens:int -> ?max_nesting:int -> ?cancelled:(unit -> bool) -> ?on_failure:(token array -> unit) -> Source.range -> token array
(** Symbol spellings use longest-match lexing. Names take precedence over
    word-shaped symbols, leaving keyword classification to the grammar.
    A symbol whose last character could continue a name, as [@c] and [+v]
    end, is not read where the next character continues a name: [@card] is
    the symbol [@] and the name [card].
    Unknown punctuation remains a symbol so syntax extensions can use it.
    A combining mark continues a name or type variable, as in [x̄] and
    [θ̂], unless a symbol in [symbols] begins with the mark: then it claims
    the mark, so with a postfix bar [n̄] is a name and a symbol. A mark
    after a numeral or a symbol is a symbol of its own, unless a declared
    symbol includes it, so brackets pair however they are marked.
    A run of digits is one numeral, unless a longer symbol starts with it.
    So is a [0] followed by [x], [b] or [o] and at least one digit of that
    base, with the longest run of such digits, of any length: the value is
    computed digit by digit, never as a machine integer. A binary or octal
    literal followed by a decimal digit of no such base is an error.
    Otherwise [0x], [0b] and [0o] are a numeral and a name.
    A backtick opens an infix operator, a name between backticks with
    nothing else between them, as [`coprime`] or [`Divisibility.coprime`]:
    it is read as the symbol [`], the tokens of the name as it is read
    anywhere, and the symbol [`], unless a symbol in [symbols] begins
    there, as an operator a notation declares does. Any other backtick
    outside comments and literals is an error: one closed later on its line
    is located across the text it encloses, and one never closed on its
    line at the backtick.
    A character that changes the direction in which text is shown, such as
    U+202E, is refused anywhere in the input, comments and literals among
    them, since it would make what a reader sees differ from what is read;
    a literal writes it as an escape. Outside comments and literals, any
    other character that would not show as itself ({!quote}) is refused
    too, rather than read as an unknown symbol.
    [cancelled] is checked before scanning and periodically while reading
    tokens, comments and embedded OCaml; cancellation raises
    [Control_exception.Cancelled].
    Invalid literals and resource-limit failures carry exact source ranges.
    Before raising [Error], [on_failure] can inspect the complete tokens before
    the malformed token. Those tokens do not certify a complete input.
    [headings] reads the rest of the line after a [section], [subsection]
    or [subsubsection] keyword that begins a command, at the start of a line
    and not after a token that continues the command before it ([.], [+]
    or [=]), as a literal [Heading_title], trimming surrounding whitespace;
    the word elsewhere, as in [def section …] or [using foo.section], is a
    name. Comments, quotes and punctuation within it are text.
    [embedded_ml] enables the theory lexer mode that reads the two braced
    OCaml fragments of an [ML Name : { … } = { … }] command using OCaml
    lexical conventions. Only a brace outside parentheses and braces in
    exactly those two positions is OCaml; the word [ML] elsewhere changes
    nothing. Square brackets do not nest here, since notation may leave
    them unpaired ({!Keywords.bracket}). A parenthesis or brace an earlier
    command left open is forgotten at a line that begins with [section],
    [subsection], [subsubsection] or [ML], where the parser starts a new
    command, so that one unclosed bracket does not change how every later
    heading and OCaml fragment reads.
    [documentation] admits documentation lines where an item can follow
    them; elsewhere, the default, one is an error at its line, since it
    would document nothing.
    [max_tokens], {!command_tokens} by default, bounds the tokens read: one
    more is an error located at it, naming the bound. *)

val scan_theory : ?cancelled:(unit -> bool) -> ?on_comment:(Source.range -> unit) -> ?on_failure:(token array -> unit) -> Source.range -> token array
(** A whole theory, read with [headings], [embedded_ml] and [documentation]
    as {!scan} reads them. [on_comment] receives the extent of each comment
    that is not documentation, a [//] line without its line break or a
    whole nested [/* … */], in source order, as it is read.  Its total number of tokens is not bounded,
    since every token takes at least one byte of the theory and dividing it
    into commands is linear: the bound applies instead to each command or
    term read from it with {!scan}, as the parser reads them. *)

val name : string -> bool
(** Whether a text is exactly one name token, as [max] is: a notation
    literal so spelled lexes as a name wherever it is written. *)

val backticked : string -> string option
(** [backticked text]: the name an operator spelled with backticks
    encloses, as [Divisibility.coprime] in [`Divisibility.coprime`], when
    [text] is exactly one such operator; otherwise [None], as for text that
    is not valid UTF-8. *)

val type_variable : string -> bool
(** Whether a text is exactly one type variable token, as [α] and [β₁₂]
    are. *)

val spelling : token -> string
(** The token as written: a name's, type variable's, numeral's or symbol's
    text, and otherwise the source it spans. *)

val spelled : token -> string -> bool
(** [spelled token text] is [spelling token = text], without allocating. *)

val quote : string -> string
(** A string literal that decodes to the text: the inverse of reading one.
    A line feed and a tab are written [\n] and [\t]; a character that would
    not show as itself, a control character, an invisible,
    direction-changing or ideographic space or mark, a noncharacter or one
    for private use, is written as a [\u{h}] escape. A byte that is not
    part of valid UTF-8 is written as U+FFFD, so text that is not UTF-8 has
    no literal that reads back as it. *)

val quote_character : Uchar.t -> string
(** A character literal that decodes to the character: the inverse of
    reading one. An apostrophe, a backslash and the characters that would
    not show as themselves are written as escapes, as {!quote} writes them. *)
