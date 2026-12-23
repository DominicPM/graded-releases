(** Located mathematical syntax, independent of type inference and kernel
    construction. Every derivation is retained until elaboration resolves it. *)
type typ = { type_node : type_node; range : Source.range }

and type_node =
  | Type_variable of string
  | Type_sorted of string * (Ident.t * Source.range) list
      (** A type variable with a sort, as [α : {order, monoid}]. The classes
          are as written, each where it is written: normalising them by superclass closure, and
          deciding which of them a dictionary is bound for, needs the
          declarations and so belongs to elaboration. *)
  | Type_name of Ident.t * typ list
  | Type_constructor of string * typ list
  | Type_notated of string * Source.range list * typ
      (** A type read through the notation named, with its literals' ranges. *)

type binder = {
  name : string;
  annotation : typ option;
  range : Source.range;
  shared : bool;
      (** Whether the binder was written in a notation's binder slot, which
          may label several abstractions of its expansion: the abstractions
          binding it, the same name written at the same range, bind variables
          of one type. *)
}

type term = { node : node; range : Source.range }

and node =
  | Name of Ident.t
  | Abbreviation of string
  | Constant of string
  | Raw_constant of Ident.t
      (** [@name]: the named kernel constant with every argument explicit. *)
  | Captured of Mixfix.capture
      (** An already constructed declaration-site term carried by notation.
          There is no source escape for this node. *)
  | Variable of string * typ
  | Typed_constant of string * typ
  | Application of term * term
  | Abstraction of binder list * term
  | Explicit_abstraction of term * term
  | Ascription of term * typ
  | Bound of string
      (** A notation's own bound variable, which no source can name: it is
          bound by an enclosing abstraction of the same expansion. *)
  | Pattern_or of term * term
  | Pattern_as of term * binder
  | Pattern_when of term * term
  | Case of term * (term * term) list
      (** [case s of C x ⇒ b | …]: a scrutinee and arms, each a pattern, a
          nested constructor, alternative, as-pattern, conditional or variable, and a body. The case
          declarations in scope give it a meaning in elaboration. *)
  | Notated of string * Source.range list * term
      (** A term read through the notation named, with the ranges of its
          literals, so that elaboration can report where notation was used. *)
  | Choice of { identity : int; readings : term list }
      (** The several readings of one span that the grammar alone cannot
          tell apart, as overloaded notation has: at least two, each well
          formed, in the grammar's order of derivations. Elaboration takes
          exactly one. A choice met twice in one term, as one in an argument
          its notation uses twice, has one [identity] and is to be read the
          same way at every use; no two different choices share an
          identity. Only {!parse_term} builds choices, never within a
          pattern, a type, or the variable of an explicit abstraction, which
          read one way, each of their readings a reading of the enclosing
          term. *)

type category = Term | Type | Type_atom | Match_pattern

type tree = Term_tree of term | Type_tree of typ

val notations : tree -> string list
(** The notations a reading goes through, in order of first use, each once:
    what tells two readings of one input apart in an ambiguity report. *)

val ambiguity : tree list -> string
(** How the given readings of one input differ, for an ambiguity report: the
    notations each goes through that some other does not, as
    [, one reads through “⊕”, another through “·”] to follow the words
    naming what is ambiguous, or nothing when they differ only in grouping. *)

val grouped_differently : tree list -> bool
(** Whether the readings group their syntax differently, as [(a ⊕ b) ⊕ c]
    and [a ⊕ (b ⊕ c)] do, so that parentheses tell them apart; readings
    through different notation of one spelling over the same operands do
    not. A choice within a reading counts as its span alone. Linear in the
    readings' size. *)

val same_reading : tree -> tree -> bool
(** Whether two readings are the same syntax wherever they are written: of
    the same form throughout, with the same names, notation, binders and
    captured terms, and the same readings of each choice in the same order,
    whatever their ranges and the identities of their choices. Elaboration
    reads one as it reads the other. *)

val ambiguous : string -> tree list -> string
(** [ambiguous what readings]: an ambiguity report beginning with [what],
    naming the notations that tell the readings apart, as {!ambiguity} does,
    and suggesting parentheses only when the readings are
    {!grouped_differently}; otherwise one spelling has several meanings,
    and the meaning must be written without its notation. *)

val section_variable : string
(** The name of the variable a {!placeholder} section abstracts over, which
    no source can write, so that it captures nothing in the other operands. *)

val template_slot : string -> string option
(** The slot a notation's own bound variable is named after, with the marks
    that keep any source from writing it removed: [Some "x"] for the
    variable bound over a template's slot [x], and [Some "section"] for
    {!section_variable}. [None] for a name a source can write. *)

val placeholder : string
(** The placeholder [·] of an operator section. In parentheses, an infix
    notation's expression with the placeholder as an operand is the function
    of that operand: [(· ≤ n)] is [λx. x ≤ n] and [(a - ·)] is [λy. a - y].
    The placeholder is the left operand of the outermost operator, or the
    leftmost of a chain of left-associative operators of its precedence, as in
    [(· + a + b)]; or the right operand, or the rightmost of a chain of
    right-associative ones, as in [(a ^ b ^ ·)]. The function's variable is a
    template variable no source can write, so a section captures nothing,
    and a nested section's placeholder is its own. A placeholder anywhere
    else, or a second one, is a [parse.placeholder] failure. *)

val parse : ?cancelled:(unit -> bool) -> ?grouped:(opening:Source.range -> closing:Source.range -> unit) ->
  Notation.t -> category -> Source.range -> (tree list, Diagnostic.t) result
(** Every reading, without choices, in the grammar's order. Reads with the
    fixed core — names, application, a name in backticks between its
    operands, [λ], parentheses, ascription, [?x], [...] and the explicit [@]
    forms — extended by the notation declarations, the logic's own among
    them, and by the {!placeholder} sections of every infix one, a name in
    backticks included. The returned candidates are
    syntax trees, possibly carrying notation captures, never proofs.
    Resource exhaustion and excessive ambiguity produce diagnostics instead
    of selecting a derivation. A tree that is not well formed, as one whose
    notation would capture a variable is, is dropped, and only when every
    tree is dropped is the failure of the deepest reported. A notation
    argument used several times by its expansion is decoded once and shared,
    and a tree that would elaborate more than {!max_expansion} nodes is
    rejected with a located diagnostic. Decoding polls [cancelled], raising
    {!Control_exception.Cancelled}, and charges the work budget. Translation is
    additionally bounded while decoding each tree, by 512 nested calls and
    {!max_expansion} template visits, including structured API declarations.
    Expanding the forest into trees is bounded as {!Earley.trees} bounds it,
    so heavily ambiguous input is rejected here where {!parse_term} reads
    it. [grouped] is told the opening and closing parenthesis of each
    group a reading decodes, a term or type read as [(t)] for [t], with the
    core's own parentheses alone and not those of an ascription, a binder,
    a section, an explicit form or a notation's literals; a group shared by
    several trees may be told more than once. *)

val parse_term : ?cancelled:(unit -> bool) -> ?grouped:(opening:Source.range -> closing:Source.range -> unit) ->
  Notation.t -> Source.range -> (term * int, Diagnostic.t) result
(** The term category's readings as one term, with a {!Choice} wherever a
    span reads several ways, rather than one tree per combination: each
    forest node is decoded once, however many trees share it, so the work
    is proportional to the forest's derivations, which {!Earley.derivations}
    bounds, rather than to the number of trees. Readings that are not well
    formed are dropped where they occur, as {!parse} drops trees, and the
    failure of the deepest is reported only when no reading remains.
    Translation's bounds apply to the whole forest, and a term of more than
    {!max_expansion} nodes, or the larger allowance of a longer input, is
    rejected: a notation argument counts at every use of it, a {!Choice}
    once with all its readings. The allowance is returned with the term,
    and bounds the nodes one elaboration of it may walk, since the
    alternatives of its choices may each walk what they share.
    Cancellation, the work budget and [grouped] are as for {!parse}, the
    groups of every reading of each choice told once. *)

val backtick_precedence : int
(** The precedence of an operator in backticks, [a `coprime` b], which
    applies the name to its operands: a relation's, 6, as [≤]'s and [=]'s.
    It does not associate, its operands are read at 7, and written alone in
    parentheses it is refused rather than read as a section. A notation may
    declare another precedence for one name ({!Notation_syntax.parse}). *)

type tables
(** What reading prepares of a notation state: its grammar and lexicon. *)

val compiled : Notation.t -> tables
(** The prepared tables of a notation state, those {!parse} reads with: built
    once per state, and kept for the states used last. The grammar extends
    the one built before it, by whichever domain ({!Earley.extend}), so that
    theories that share an ancestor's notation share its grammar, and one
    that adds a notation takes storage for what that notation adds. *)

type lexicon
(** How a notation's spellings are lexed: built once per notation state and
    shared by every reader of it. *)

val lexicon : Notation.t -> lexicon
(** The lexicon of a notation state, cached by the state's identity apart
    from its grammar, so lexing with it builds no grammar. *)

val lexicon_symbols : lexicon -> Lexer.symbols
(** The prepared symbol spellings to lex with: the core's structural
    symbols and every literal of the notation. *)

val marking_literals : lexicon -> string list
(** The literals that begin with a combining mark, which the lexer lets
    claim a mark after a letter, as a postfix bar does in [n̄]. *)

val lexes_apart : Notation.t -> string -> string -> bool
(** [lexes_apart notation left right]: whether [left] written against
    [right], with no space between, is still read as those two tokens under
    [notation]'s spellings, rather than merged into another. Text that is
    not valid UTF-8 is never read as two tokens. *)

val begins_apart : Notation.t -> string -> string -> bool
(** [begins_apart notation left right]: whether [left] written against the
    text [right], with no space between, still ends a token where [left]
    ends, so that [right] is read as written, as [#] before [m] is in
    [e#m]. Only that first token is read, so [right] may be the beginning
    of a longer text: what does not lex after the first token, as a literal
    cut short, does not bear on it. Text that is not valid UTF-8 is not
    read apart. *)

val token_spelling : lexicon -> string -> string option
(** The token a core spelling is read as: [\\] for [λ]. *)

val max_expansion : int
(** The most syntax nodes one candidate tree of a short input may expand
    to. A longer input may expand to a bounded number of nodes for each of
    its tokens, up to the ceiling its parse chart has. *)

val max_readings : int
(** The most readings of one piece of syntax that are spelt out one by one,
    as a pattern's are within {!parse_term}'s choices; the same bound
    applies to readings explored one by one in elaboration. *)
