(** The state of one parse and its reading of tokens: what a parse is reading
    against, the types and preterms of inference and their unification, and
    the helpers that read names and types at a cursor. Internal to {!Parser}. *)

open Kernel

open Parse_types

module Int_map : Map.S with type key = int

exception Rejected of Diagnostic.t

(** How a declaration reader sees a lexical token: a word, which a name
    and a word of notation are, a type variable, a symbol or a string; past
    the last token, the end. A reader's cursor moves over the lexer's own
    tokens, and each is seen this way only when the reader looks at it. *)
type token = Ident of string | Tyvar_tok of string | Sym of string | Quoted of string | Eof

(** A declaration's tokens, without its documentation lines; where the input
    ends; and each block of documentation lines with the index of the token
    after it. *)
type lexed = {
  lexicon : Math_syntax.lexicon;
  tokens : Lexer.token array;
  finish : Source.range;
  blocks : (int * Documentation.block) list;
}

(** What every reading keeps apart from its own names: the free variables
    of the alias and notation tables, and the names of those variables'
    type variables. *)
type avoidance = { variables : Kernel.term list; type_variables : string list }

(** Types during inference: user type variables, system type variables to be
    solved, and applied constructors. *)
type pretype = Utv of string | Stv of int | Ptycon of string * pretype list

(** Terms during inference, with the result type of each application.

    A {!Pdict} is a dictionary the source left implicit. It carries the
    constraint itself — the class and the pretype it is needed at — rather
    than an index into a side table, so a discarded candidate reading
    leaves nothing behind and {!select} needs no further state to restore.
    It also carries the variables lexically in scope where the method was
    written, because by the time a declaration is finished the parser's own
    scope has moved on. A {!Pmatch} carries the range of its case
    expression, where a case analysis that covers too little or too much is
    refused. *)
type preterm =
  | Pvar of string * pretype
  | Pconst of string * pretype
  | Pcomb of preterm * preterm * pretype
  | Pabs of preterm * preterm
  | Pdict of string * pretype * (string * pretype) list * Source.range
  | Pmatch of preterm * (prepattern * preterm) list * pretype * Source.range
and prepattern =
  | PPvariable of preterm
  | PPconstructor of preterm * prepattern list
  | PPor of prepattern * prepattern
  | PPas of prepattern * preterm
  | PPwhen of prepattern * preterm
  | PPliteral of preterm
  | PPalias of Pattern_alias.entry * (simple_type * pretype) list * prepattern list

(** Each name written in the text being read, at its range, with the
    pretype the reading gives it, latest first. Readings that mean
    different things are compared by them. *)
type leaf = { written : Source.range; leaf_type : pretype; variable : bool }

type alias_instance = {
  placeholder : string;
  canonical : string;
  value : term;
  types : (simple_type * pretype) list;
  holes : (term * pretype * (string * pretype) list * Source.range) list;
  (** Each hole {!Dictionary.holes} left in [value], with its class type,
      and the variables in scope and the source range where it is resolved. *)
  contracted : bool;
  (** Whether the instance is a proof's term abbreviation, whose value,
      where it is applied, is contracted with its arguments. *)
}

(** The parser state: the remaining tokens, the free variables met so far,
    the variables bound in scope, and the type constructors that are being
    declared and so are not yet in the theory. *)
type state = {
  source : Source.t;
  lexed : lexed;
  (** The tokens and documentation blocks the cursor moves over. *)
  mutable members : member list;
  (** The members read so far, newest first. *)
  mutable claimed_blocks : Documentation.block list;
  (** Only claimed blocks, so undocumented members do not enlarge the
      search for an already claimed documentation block. *)
  mutable consumed : int;
  (** The cursor: the index of the next token. *)
  mutable frees : (string * pretype) list;
  mutable bound : (string * pretype) list;
  mutable coherent_parents : bool;
  pending : (string * simple_type list * simple_type) list;
  scope : Namespace.t;
  mutable declaring_type : (string * pretype list) list;
  mutable declaring_member : string option;
  (** The member of a type being declared whose type is being read, as a
      diagnostic about a recursive occurrence in it names it: “constructor
      Cons”, say. *)
  mutable nonuniform : bool;
  (** Whether a recursive occurrence of a type being declared may apply it
      to other arguments than its declared parameters when it is the whole
      type read, as a datatype's constructor field may be: [seq (α × α)] in
      a declaration of [seq α]. The declaration's package decides which such
      fields it supports; any other such occurrence, inside another type or
      in codata, is refused while the type is read. *)
  mutable type_parameters : string list option;
  mutable defining : (string list * string * pretype * (string * pretype) list) list;
  mutable recursive_calls : (string * pretype * pretype * Source.range) list option;
  (** [None] while a definition is read as usual, its recursive calls at
      the type of its header. [Some calls] while a clause that failed is
      read again to find out whether it calls its function at another
      instance of that type: each recursive reference is then given a
      fresh instance of its function's type, and [calls] lists, newest
      first, each reference's canonical name, declared type, instance and
      range. *)
  mutable pattern_variables : bool;
  mutable patterned : string list;
  (** The variables a pattern introduced, as a definition's left-hand side
      does: they are bound there explicitly, even though the equation's
      other side reads them as free. *)
  abbreviations : (string * (term * term)) list;
  fixed_types : simple_type list;
  (** The type variables of the variables the context fixes, of the
      propositions it assumes and of the claim being proved, [?thesis] and
      [?case], in which a term abbreviation's value is not polymorphic. *)
  mutable named_aliases : alias_instance list;
  mutable alias_count : int;
  reserved_names : (string, unit) Hashtbl.t;
  spans : (int * int, bool) Hashtbl.t;
  (** Which spans of tokens have been found to read as a term. *)
  delimiters : (int * int, int * (arms:bool -> int -> bool)) Hashtbl.t;
  (** For each fragment taken up to a stop, by the offsets of its text, the
      index of its first token and the stop that ended it, so that whether
      other text would end it at the same place can be asked again. *)
  mutable shared : ((string * Source.range) * pretype) list;
  (** The type of each binder written in a binder slot of the notation
      being elaborated, by name and range, which every abstraction the
      slot labels binds at. *)
}

type snapshot = {
  issued : int;
  solved : pretype Int_map.t;
  free_variables : (string * pretype) list;
  bound_variables : (string * pretype) list;
  observed : (unit -> occurrence) list;
  written_names : leaf list;
  applied_notations : (string * Source.range) list;
  instances : alias_instance list;
  instance_count : int;
  binder_types : ((string * Source.range) * pretype) list;
  made : (int * pretype) Int_map.t;
  defaults : (pretype * string) list;
  probes : (unit -> term option) list;
}

(** Every reading of a choice failed, each for the reasons given. *)
exception Unreadable of Diagnostic.t list

(** A reading being tried on its own met a choice that only the rest of
    the term can settle. *)
exception Undetermined

(** Elaborating a term walked more nodes than its allowance: not a failure
    of the reading being elaborated, which is not dropped for it, but of
    the whole term. *)
exception Oversized of Diagnostic.t

(** How a reading of a choice fared when tried on its own in the state
    where the choice was met: it failed; it elaborated, with its result,
    the state after it and the variables it may have solved kept, or only
    remembered to; or it met a choice it cannot settle alone. *)
type trial = Failed of Diagnostic.t list | Elaborated of preterm * snapshot * int list | Elaborates | Open | Duplicate

(** A trial as remembered for a later meeting of the same choice in an
    equivalent state, without its result. A reading that elaborated
    exactly as an earlier one did is remembered as a duplicate. *)
type outcome = Fails of Diagnostic.t list | Succeeds | Undecided | Duplicates

(** What a choice's readings can depend on in a state: for each name they
    mention, its type if bound and its type if free, and the types of the
    binders of the notation being elaborated, each solved as far as the
    state solves it and with its unsolved variables numbered in order of
    appearance, whether names are read as pattern variables, and the
    type the choice is expected at, with the types of the dictionaries
    still open that the function it is an argument of carries, if the
    enclosing term already fixes one. Readings tried in two states with
    the same view fare alike, since elaboration reads nothing else of the
    state and fresh variables are fresh in both. *)
type view =
  bool * (string * (pretype option * pretype option)) list * ((string * int * int) * pretype) list
  * (pretype * pretype list) option

(** What is remembered of one choice: the names its readings mention, the
    choices within it, and its readings' outcomes by view. *)
type memory = {
  names : string list;
  within : int list;
  outcomes : (view, outcome list) Hashtbl.t;
}

(** The exploration of packed syntax's readings: depth first, elaborating
    the whole term again for each branch. [forced] are the readings to
    take at the first branching choices met, in the order met, [found]
    the number of readings left at each branching choice met beyond them,
    newest first, and [trying] how many trials enclose the elaboration.
    [deferred] counts the choices a trial met and could not settle alone,
    which it read as a value of unknown type so as to go on checking the
    rest of its reading. [walked] counts the nodes this exploration has
    elaborated, which may not pass [allowance], the term's
    ({!Math_syntax.parse_term}). [memories], the [choices] met by identity, and the failures of the
    readings dropped, which are those of every reading that takes them,
    are shared by all the branches. *)
type search = {
  forced : int list;
  mutable met : int;
  mutable found : int list;
  mutable trying : int;
  mutable deferred : int;
  mutable walked : int;
  allowance : int;
  memories : (int, (Math_syntax.term * memory) list) Hashtbl.t;
  choices : (int, Math_syntax.term) Hashtbl.t;
  dropped : Diagnostic.t list ref;
}

(** A reading's result as its trial's state solves it, compared by
    value: a dictionary by where it was written. *)
type traced =
  | Traced_variable of string * pretype
  | Traced_constant of string * pretype
  | Traced_application of traced * traced * pretype
  | Traced_abstraction of traced * traced
  | Traced_dictionary of string * pretype * (string * pretype) list * int * int

(** How a preferred notation settles several meanings. *)
type preference =
  | Preferred of int  (** the meaning at this position is taken *)
  | Unequal of string  (** it would decide, but the meanings type the text unequally, as this says *)
  | Undecided

(** One parse: the syntax it reads against, how it learns it has been
    cancelled, and what inference has found so far. Each parse owns its
    inference tables, so concurrent and nested parses cannot reset another
    parse's bindings. *)
type session = {
  context : Syntax_context.t;
  cancelled : unit -> bool;
  signature : Kernel.signature;
  notation : Notation.t;
  classes : Class_registry.state;
  occurrences : (unit -> occurrence) list ref;
  assumption_ranges : Source.range list ref;
  (** Where each written [assumes] entry of a lemma lies, label included, in the order written. *)
  obtained_cases : obtained_case list ref;
  declared_defaults : (Ident.t * Type_default.default list) option ref;
  (** The defaults the header of the declaration just read gives its
      constant's type variables, if it gives any. *)
  leaves : leaf list ref;
  notated : (string * Source.range) list ref;
  (** Each notation the reading applied, by name, at the whole text it
      spans, its operands included, latest first. *)
  counter : int ref;
  (** The last system type variable issued. *)
  bindings : pretype Int_map.t ref;
  (** The solved system type variables, kept in a persistent map so that
      a snapshot of them is the map itself rather than a copy. *)
  solving : int list ref;
  (** Every system type variable {!unify} has solved, latest first.  It is
      never restored, so the variables a trial solves are among those it
      added, whatever the trial restored within itself. *)
  built : (type_syntax, simple_type) Hashtbl.t;
  (** The types this parse has built, by their syntax.  A declaration names
      the same few types at most of its subterms, and each is built once. *)
  display_scope : Namespace.t ref;
  (** The scope in which diagnostics name types: that of the latest reading
      this session began. *)
  scope_type_spellings : (Namespace.t * string list) option ref;
  (** The spellings of the type constructors in a scope: each kernel type
      whose namespace is visible there, as short as the scope allows and by
      its basename. They are only wanted when a Latin type variable is read,
      so they are computed then, once for the session's scope. *)
  decided : (int * pretype) Int_map.t ref;
  (** For each choice a reading has decided, by identity, the reading taken
      and its type. *)
  taken_defaults : (pretype * string) list ref;
  (* Defaults taken by a speculative reading are part of its inference state:
     a rejected reading must not contribute notes to a later diagnostic. *)
  search : search option ref;
  reread : (outer:Source.range -> Source.range -> string -> term list) option;
  (** How the reader that began this session reads its source again with
      other text in place of some of it ({!Parse_types.written}):
      given the extent of a term, its parentheses included, and the text
      within them to replace, the terms the reading of the rewritten source
      elaborates at that extent. [None] for a reader that cannot. *)
  probe : Source.range option;
  (** In a session that reads a rewritten source, the extent of the text
      written in place of a term, whose elaborations are kept in [probes]. *)
  probes : (unit -> term option) list ref;
  (** The term elaborated at [probe], once for each time the reading
      elaborates it, converted when asked for, latest first. *)
}

val protect_callback : ('a -> 'b) -> 'a -> 'b
(** A callback's exception is not a refusal of the source, even when it uses
   the same exception constructors as the parser. Preserve its backtrace
   across the parser's diagnostic boundaries. *)

val reraise_callback : exn -> Printexc.raw_backtrace -> 'a
(** Re-raise a callback's exception with the backtrace it was first raised with. *)

val located : ?code:Diagnostic.code -> Source.range -> (unit -> 'a) -> 'a
(** Run an action, reporting a refusal it raises as a diagnostic at [range]. *)

val lex : ?documentation:bool -> ?cancelled:(unit -> bool) -> scope:Namespace.t -> Notation.t -> Source.range -> lexed
(** A declaration's tokens, lexed with the spellings of the notation in
    [scope], exactly as the mathematical parser lexes every term read from
    them, so the declaration reader and the term parser agree on where a
    bar, a closing bracket or a term ends. With [documentation],
    documentation lines are gathered into blocks; otherwise one is an
    error, since nothing in the input could be documented by it. *)

val word_text : token -> string option
(** The text of an {!Ident}. *)

val symbol_text : token -> string option
(** The text of a {!Sym}. *)

val type_variable_text : token -> string option
(** The text of a {!Tyvar_tok}. *)

val undotted_name : token -> string option
(** The text of an {!Ident} or {!Tyvar_tok} with no dot in it: a parameter. *)

val word_or_string_text : token -> string option
(** The text of an {!Ident} or a {!Quoted}, where a name may be written either way. *)

val view : lexed -> int -> token
(** The reader's view of the token at an index, [Eof] past the last. *)

val leading : lexed -> int -> token list
(** The views of at most [count] leading tokens, ending with [Eof] when the
    input ends among them. *)

val table_avoidance : Syntax_context.t -> avoidance
(** The variables and type variables reading must avoid, those of aliases and notation in scope, computed once for each pair of tables. *)

val start_session : ?cancelled:(unit -> bool) -> ?reread:(outer:Source.range -> Source.range -> string -> term list) ->
  ?probe:Source.range -> Syntax_context.t -> session
(** A session with nothing yet found. By default it is never cancelled,
    cannot read its source again and probes nothing. *)

val occurrence : session -> Source.range -> Parse_types.occurrence_kind -> unit
(** Record, for the selected reading only, that this range is an occurrence of the given kind. *)

val pattern_terms : prepattern -> preterm list
(** The preterms of a pattern, in order of appearance. *)

val fresh : session -> unit -> pretype
(** A fresh system type variable. *)

val resolve : session -> pretype -> pretype
(** A pretype with every solved system variable replaced by its solution:
    the pretype itself, physically, where it has none, so that a solution
    already resolved is neither copied nor recorded again. *)

val to_type : session -> (int -> string) -> pretype -> simple_type
(** Convert a solved pretype using the supplied names for inference variables. *)

val user_tyvars : session -> pretype -> string list -> string list
(** The user type variables of a pretype, accumulated. *)

val namer : session -> string list -> 'a -> string
(** Names for the type variables that inference leaves unconstrained: [α],
    [β], [γ], and so on in order of first appearance, avoiding [used], the
    type variables of the tables' free variables, and the letters a
    notation claims as literals, as [ε] is the empty resource where the
    separation algebra's notation is in scope: such a letter is read as the
    notation, so a type variable named by it could not be written back. *)

val inferred_type : session -> pretype -> Parse_types.inferred_type
(** Diagnostic metadata records only inference variables as flexible;
    written and fixed type variables retain their actual rigidity. *)

val show_pretype : session -> pretype -> string
(** Diagnostic types retain unsolved variables, written [?n], rather than
    hiding the conflict. Otherwise they are written as the printer writes
    types: by the type notation in scope spelt in Unicode, as [α → β], and
    else with a constructor before its arguments and its name as short as
    the scope allows, as [list α]. *)

val unifies : session -> pretype -> pretype -> bool
(** Whether two pretypes can be made equal, extending the session's bindings
    as {!unify} does; what was solved before a mismatch stays solved, so a
    trial restores the bindings itself. *)

val unify : session -> pretype -> pretype -> unit
(** Unify two pretypes, extending {!bindings}. *)

val pfun : pretype -> pretype -> pretype
(** The function pretype. *)

val of_type : simple_type -> pretype
(** The pretype of a type, keeping its type variables. *)

val instance : session -> simple_type -> pretype
(** A fresh instance of a constant's generic type. *)

val pretype_of : preterm -> pretype
(** The pretype of a preterm. *)

val pcomb : session -> preterm -> preterm -> preterm
(** An application, unifying the function's domain with the argument's type. *)

val pconst : session -> ?bound:(string * pretype) list -> range:Source.range -> string -> preterm
(** A constant at a fresh instance of its generic type, with a dictionary
    hole for each class its declaration constrains.

    This is the only place a dictionary is generated, which is why notation
    needs no change: an infix, a mixfix expansion and a bare name all reach
    a constant through here. It deliberately does not cover the explicit
    [@c(name, ty)] form, which therefore remains a dictionary-free escape
    hatch and a lossless one. *)

val location : state -> int -> Source.range
(** The range of the token the cursor stands on, for the constants a
    declaration reader generates itself rather than reads. *)

val cursor : state -> Source.range
(** The range of the next unread token. *)

val previous : state -> Source.range
(** The range of the token just read, or of the first if none has been. *)

val read_since : state -> int -> Source.range
(** The range of the tokens read from the index [first] up to the cursor,
    or of the token at [first] if none has been read since. *)

val malformed : Source.range -> string -> 'a
(** Refuse a declaration's text at the range as not of the form the
    declaration takes, as a [parse.expected] diagnostic. *)

val refused : Source.range -> string -> 'a
(** Refuse, at the range, a declaration of a well-formed shape that breaks
    a rule of declarations of its kind, as a [declaration.failed]
    diagnostic. *)

val checked : Source.range -> (unit -> 'a) -> 'a
(** Run the check of a declaration read at the range, refusing the
    declaration there, as {!refused} does, when the check raises
    {!Refusal.Refused}. *)

val token_at : state -> int -> token
(** The token at an index, as the reader sees it. *)

val peek : state -> token
(** The next token. *)

val at_end : state -> bool
(** Whether every token has been read. *)

val another_alternative : state -> string -> bool
(** Whether another alternative follows: reads a [|] and answers [true], answers
    [false] at the end of the input, and refuses anything else, as [wanted]
    does, with the given description. *)

val ahead : state -> int -> token list
(** The next [count] tokens, through the end. *)

val advance : state -> unit
(** Consume the next token. *)

val found : state -> Lexer.token option
(** The lexer's token at the cursor, for saying what was found there;
    [None] at the end of the input. *)

val wanted : state -> string -> 'a
(** Refuse the token at the cursor ({!malformed}), saying what was expected
    there and what was found. *)

val expect : state -> token -> unit
(** Consume a given token, or fail. *)

val resolve_name : state -> (string -> bool) -> string -> string
(** Signature lookup distinguishes missing names from ambiguous opens. *)

val type_name : session -> state -> string -> string
(** The canonical name of a written type, preferring the types being declared. *)

val class_at : session -> state -> Source.range -> Ident.t -> Ident.t
(** A class written at [range], resolved and recorded there; a name no
    class answers to is refused there as unknown. *)

val sort_basis : session -> Ident.t list -> Ident.t list
(** The classes of a sort a dictionary is bound for: those no other class
    of the sort reaches. A subclass's dictionary already carries its
    superclasses', and binding a second would be a different preorder at
    the same type, which is not what [{order, preorder}] means. *)

val dictionary_binding : string -> Ident.t -> string * pretype
(** The dictionary a constraint at a type variable becomes, named by
    {!Instance_spec.dictionary_name}. *)

val sorted_dictionary : session -> state -> string -> Ident.t -> unit
(** A constraint written as a sort becomes a free dictionary variable,
    which a statement universally quantifies like any other. *)

val resembled_constant : session -> state -> String.t -> pretype -> unit -> String.t option
(** The constant in scope that an unqualified name read as a free variable
    is a near miss of, if any: a misspelt constant is otherwise silently a
    variable, which a statement then quantifies. A name of fewer than three
    letters, as [xs] is, is a deliberate variable, and so is a pattern's.
    Only constants that begin as the name does are compared, so the work
    is bounded by those, not by the whole signature. A near miss is a
    single slip at every length: one inserted, deleted or substituted code
    point, or two neighbouring ones swapped ({!Spelling.distance} one). Two
    or more edits make another word, as [old_value] is beside [one_value]
    and [powers] beside [powerset], however long the name. For short
    names, a single letter substitution is too weak a signal as well
    ([left] versus [lift]); retain insertions, deletions and
    transpositions. The final inferred type must admit the replacement,
    too. Delay the type test until inference has finished, keeping
    speculative substitutions private. *)

val elaborate_type : session -> state -> Math_syntax.typ -> pretype
(** Elaborate a type syntax tree against the actual signature. Syntax can
    describe an application before constructor arity is known. *)

val named_alias : session -> ?range:Source.range -> ?rigid:simple_type list -> ?contracted:bool -> state -> string -> term -> preterm
(** Instantiate only the polymorphic part of an alias. Types occurring in
    captured parameters stay rigid, as do the [rigid] ones (none by
    default). Delayed, capture-avoiding substitution keeps those parameters
    distinct from binders at the use site. A [contracted] instance
    (by default not) is a proof's term abbreviation, whose value is
    contracted with the arguments it is applied to. *)

val identifier : session -> state -> range:Source.range -> string -> preterm
(** What a written name denotes here: a bound variable, a constant, or else a free variable, as the module documentation of {!Parser} sets out. *)

val application : session -> Source.range -> Source.range -> preterm -> preterm -> preterm
(** The refusal shows the two types as they were before [pcomb] began to
   unify them, from the solutions then, which a persistent map keeps; they
   are shown only for a refusal, since showing a type shortens every name
   in it, which costs more than the application itself. *)
