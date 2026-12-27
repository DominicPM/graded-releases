(** Extensible context-free parsing with a shared packed parse forest.
    Left recursion and nullable productions are supported, and right
    recursion costs work linear in the length of the chain it reads.
    Ambiguity remains explicit until a caller elaborates the candidate
    trees. *)
type token_class = Name | Type_variable | String_literal
  | Character_literal  (** A character literal, as ['a']. *)
  | Numeral  (** A decimal numeral of at least 2, without leading zeros. *)

(** A set of words, kept as a table that sets of nearly the same words share
    ({!Shared_table}): a grammar may exclude every literal of its notation. *)
type words

val words : ?near:words -> string list -> words
(** The set of these words, whatever [near] is: one that nearly agrees with
    it, as the earlier grammar's does, makes the set cheaper to build. *)

type terminal =
  | Literal of string
  | Literals of string list  (** Any one of several spellings of one token. *)
  | Class of token_class
  | Name_except of words
  | Any_except of words
  | Attached of terminal
      (** The terminal, at a token that is left-bound: one touching the token
          before it, where that token ends an operand, as [\[] does in
          [f\[A\]]. A name, numeral, string or type variable always ends an
          operand. A symbol ends one where some reading of the input takes
          it as the last symbol of a production of more than one, as [)]
          ends a group: the bar that closes [|f|] in [|f|\[A\]] does, and
          the one that opens [|\[a, b\]|] does not, though both are spelled
          alike. *)
  | Detached of terminal  (** The terminal, at a token that is not left-bound. *)

type symbol = Terminal of terminal | Nonterminal of string

(** A production: its [name], unique in its grammar, which diagnostics
    call it by, and its [label], which a reader of the trees and forests
    built from it tells it by. *)
type 'label production = { name : string; label : 'label; category : string; symbols : symbol list }

type 'label grammar

val grammar : 'label production list -> 'label grammar
(** Check unique production names and reject references to undefined
    categories. *)

val extend : same_label:('label -> 'label -> bool) -> 'label grammar -> 'label production list -> 'label grammar
(** [extend ~same_label earlier productions] parses exactly as
    [grammar productions] does, in the same order and with the same
    diagnostics, and shares with [earlier] everything the two have in
    common: a production of the same name, category, symbols and label (by
    [same_label]) is [earlier]'s own, with what was prepared of it, and so
    are the tables of each category whose productions are unchanged. So a
    grammar that adds a few productions to another takes storage for those,
    and for a word for each production. Productions of [earlier] that are not
    given again are dropped. *)

type 'label forest

type statistics = { states : int; nodes : int; edges : int }

val statistics : _ forest -> statistics

type failure = {
  diagnostic : Diagnostic.t;
  expected_classes : token_class list;
      (** The token classes the diagnostic says could have come next, so
          that a caller need not read them back from its message. *)
}

val parse : ?allowance:Parse_allowance.t -> ?cancelled:(unit -> bool) -> ?unlisted:string list -> 'label grammar -> start:string ->
  Source.range -> Lexer.token array -> ('label forest, failure) result
(** Preserve every derivation in shared nodes. Failure is reported at the
    farthest input position the parse reached, naming the token found there
    and what could have followed: token classes, and literals quoted. The
    literals in [unlisted], such as a grammar's explicit escape forms, are
    never named. When there are too many literals to list, the message counts
    the rest and an explanation lists them all. When the input ends inside a
    construct that opened with a literal and wants only its closing one, as
    [\[a; b] does, the innermost such construct is reported unclosed at its
    opening, with the closings it could take. All tokens must belong to the
    supplied source range, in source order, and there must be fewer than
    2{^30} of them; otherwise [Invalid_argument] is raised. A token written
    against a symbol is read as bound to the item before it only in the
    readings that take that symbol to end an operand, each reading on its
    own, as the bracket after the middle bar of [|x |\[a, b\]| |] is read
    unbound in the reading where the bar opens. Every state, node and edge built
    spends an item of [allowance], by default that of an input of as many
    tokens ({!Parse_allowance.for_tokens}); an input that needs more is
    refused at the text read so far with [parse.resource], as an exhausted
    budget and not a verdict on the input ({!Diagnostic.exhaustion}). Parsing polls [cancelled] and
    raises {!Control_exception.Cancelled} once it answers [true]. *)

(** A reading of the input: each branch with the production it reads by,
    shared with the grammar. *)
type 'label tree =
  | Leaf of Lexer.token
  | Branch of { production : 'label production; range : Source.range; children : 'label tree list }

val trees : ?max_trees:int -> ?max_work:int -> ?max_depth:int -> 'label forest ->
  ('label tree list, Diagnostic.t) result
(** Bounded forest expansion. Cyclic derivations and excessive ambiguity are
    explicit diagnostics, never silently resolved by production order; an
    ambiguity names the productions competing where the alternatives
    multiply, and suggests parentheses only when some ambiguous node splits
    its tokens among its children in more than one way, as
    {!groupings_differ} says.
    [max_depth] (default 512) bounds how deeply branches nest: the depth of a
    tree, however long its productions' bodies. *)

(** The forest as shared nodes rather than expanded trees: a node with every
    way it derives its tokens, its children shared wherever the forest
    shares them. A node's [identity] is unique within one forest. *)
type 'label packed =
  | Lexeme of Lexer.token
  | Packed of { identity : int; range : Source.range; derivations : 'label derivation list }

and 'label derivation = { production : 'label production; children : 'label packed list }

val derivations : ?max_work:int -> 'label forest -> ('label packed, Diagnostic.t) result
(** The packed root. Derivations are in the order {!trees} enumerates them,
    so expanding every node's derivations, children left to right, yields
    {!trees}' trees in its order. Each node is built once, so the work is
    proportional to the forest's derivations, which [max_work] (default
    100 000) bounds. Nothing else bounds how deeply the forest nests: a
    long chain of right-open notation, as of binds, packs as a short one
    does. Cyclic derivations are rejected with [parse.cyclic], and an
    exceeded limit with [parse.resource]. *)

val groupings_differ : _ packed -> bool
(** Whether some node of the subforest splits its tokens among its children
    in more than one way, as the readings [(a b) c] and [a (b c)] do: then
    parentheses can tell readings apart. Several productions over the same
    split, as overloaded notation is, differ in meaning only. Linear in the
    subforest. *)

val divergence : 'label tree -> 'label tree -> (Source.range * string * string) option
(** Where two readings of one input first part, outermost and leftmost
    first: the range of the subtree they disagree on and the production each
    reads it through. Nothing for identical readings. *)
