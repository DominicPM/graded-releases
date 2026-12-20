(** Structured, hygienic mathematical notation. Constants in expansions are
    canonical kernel names; parameters refer to user-written syntax, never to
    interpolated source text. *)

(** The spellings of one literal token. Each is read; the first is printed,
    except that ASCII display prints the first spelling written in ASCII,
    where there is one. *)
type spellings = string list

type item =
  | Literal of spellings
  | Argument of string * int
  | Sequence of string * int * spellings
      (** Zero or more expressions at the precedence, separated by the literal. *)
  | Binder of string
      (** Exactly one bound variable, optionally typed at the use site. A
          term's expansion may abstract over the slot in several places, none
          inside another: each abstraction binds the variable written, at one
          type, as [A n =O[n → F] B n] abstracts both [A n] and [B n] over
          [n]. A pattern's template abstracts over each slot once. *)
  | Binders of string
      (** One or more bound variables. The notation is iterated over them
          through the argument slot that ends its pattern, so [∀x y. P] reads
          as [∀x. ∀y. P], and prints collapsed again. Each instance
          abstracts over its variable as a {!Binder} slot does. *)
  | Numeral of string
      (** A decimal numeral of at least 2, as [42]. *)
  | Character of string
      (** A character literal, as ['a'], a [Lexer.Character] token. *)
  | Text of string
      (** A string literal, as ["ab"], a [Lexer.String] token. *)
  | Category of string * string
      (** A slot reading syntax of a category, by its canonical name: one of
          the productions declared in it. Only productions and translated
          notation have category slots. *)

val is_literal : item -> bool
(** Whether an item is a {!Literal}. *)

val is_argument : item -> bool
(** Whether an item is an {!Argument} slot. *)

val is_category : item -> bool
(** Whether an item is a {!Category} slot. *)

val is_binder : item -> bool
(** Whether an item is a single {!Binder} slot. *)

val is_binders : item -> bool
(** Whether an item is an iterated {!Binders} slot. *)

val is_sequence : item -> bool
(** Whether an item is a {!Sequence} slot. *)

val literal_spellings : item -> spellings option
(** The spellings of a {!Literal}. *)

val value_slots : item list -> item list
(** The argument and category slots of a pattern, in order: what an equation
    takes apart and a call passes. *)

val slot_category : item -> string option
(** The syntax category a {!Category} slot reads. *)

val character_slot : item -> string option
(** The name of a {!Character} slot. *)

val text_slot : item -> string option
(** The name of a {!Text} slot. *)

val binder_slot : item -> string option
(** The name of a single {!Binder} slot. *)

val argument_precedence : item -> int option
(** The precedence of an {!Argument} slot alone. *)

val numeral_slot : item -> string option
(** The name of a {!Numeral} slot. *)

val spelled_item : item -> spellings option
(** The spellings a {!Literal} or a {!Sequence}'s separator is written with. *)

val pattern_slot : item -> string option
(** The name of a slot a pattern reads a binding through: a {!Binder} or a
    {!Category}. *)

val binding_slot : item -> string option
(** The name of a {!Binder} or {!Binders} slot. *)

val argument_slot : item -> string option
(** The name of an {!Argument} slot. *)

val binders_slot : item -> string option
(** The name of a {!Binders} slot. *)

val item_precedence : item -> int option
(** The precedence of an {!Argument} or {!Sequence}. *)

val sequence_separator : item -> spellings option
(** The separator of a {!Sequence}. *)

val reads_token : item -> bool
(** Whether an item consumes a token of the input. *)

type capture = private {value : Kernel.term; specialises : bool}
(** A checked template leaf and whether locale interpretation acts on it. *)

val scoped_capture : Kernel.term -> capture
(** A declaration-site term interpreted with the surrounding locale. *)

val constant_scheme : Kernel.term -> capture
(** A constant at its written type scheme, freshly instantiated at each use.
    A surrounding notation can embed it without binding its type variables.
    @raise Invalid_argument if the term is not a constant. *)

val equal_capture : capture -> capture -> bool
(** Equal type scopes and alpha-equivalent terms. *)

type term =
  | Parameter of string
  | Constant of string
  | Captured of capture
      (** A declaration-site term, substituted capture-avoidingly after type
          inference. Types of free variables stay rigid; other type variables
          are instantiated freshly at each occurrence. *)
  | Application of term * term
  | Abstraction of string * term
      (** Over a binder slot, or over a template variable of the notation's
          own, which no source can name and so none can capture. *)
  | Local of string
      (** The variable of an enclosing abstraction: a template variable, or
          the one a binder slot binds, as [x] is in [∀x. x ∈ s ⇒ body]. *)
  | Fold of term * term * string
  | Binary of term * term * term * string
      (** [Binary (one, bit0, bit1, slot)] is the numeral in the slot in
          binary: [one] for 1, and [bit0 n] and [bit1 n] for [2n] and
          [2n + 1]. The three are closed templates. *)
  | Scalar of term * term * term * string
      (** [Scalar (zero, one, positive, slot)] is the code of the character
          in the slot, its Unicode scalar value, as a natural numeral is
          written: [zero] for 0, [one] for 1, and otherwise [positive], in
          which [Binary (one', bit0, bit1, slot)] spells the code in binary.
          [zero] and [one] are closed templates. The slot is a character
          slot, or the string slot of an enclosing {!Characters} template's
          element, where it stands for each character of the string in
          turn. *)
  | Characters of term * term * term * string
      (** [Characters (cons, nil, element, slot)] is the string in the slot
          as a right fold of [cons] over its characters, each the [element]
          template, ending in [nil]: [""] is [nil], and ["ab"] is
          [cons a (cons b nil)] for the elements [a] and [b] of its
          characters. [cons] and [nil] are closed templates. *)
  | Call of string * term list
      (** In a translation's equation: the translation of another translated
          notation, or of this one, applied to equation variables, as
          [tuple y rest] in the equations of [(x, y, …)]. *)

val constant_name : term -> string option
(** The name of a {!Constant}. *)

val parameter_name : term -> string option
(** The name of a {!Parameter}. *)

(** An equation's argument: a variable standing for the argument, or, at a
    category slot, a production by canonical name with a variable for each
    of its slots, in order. *)
type argument = Variable of string | Construct of string * string list

(** [notation (arguments) = body]: where the arguments match, the notation
    means the body, a template over the equation's variables. *)
type equation = { arguments : argument list; body : term }

type typ =
  | Type_parameter of string
  | Type_constructor of string * typ list
  | Type_binary of string * string * string * string
      (** [Type_binary (base, double, successor, slot)] is the numeral in the
          slot, at least 2, as the type of its binary digits: the most
          significant digit is the nullary type constructor [base], and each
          digit after it applies the unary constructor [double] for a digit 0
          or [successor] for a digit 1, so [12], which is [1100] in binary, is
          [double (double (successor base))]. The constructors are canonical
          names. *)

val type_specificity : typ -> int
(** Rank expanded type templates by constructors and repeated parameters. *)

type term_notation = {
  template : term;
  operator : term option;
      (** The operator of a declaration written as an infix, prefix or
          binder shorthand: the expansion applies it to the operands, or to
          the abstraction over the bound variables, and the operator alone is
          written by its literals in parentheses, as [(+)], [(¬)] or
          [(UNION ALL)]. A postfix shorthand has none. *)
  scope : (string * string list) list;
      (** The argument slots each binder slot declares in its scope. A binder
          with no declaration scopes over whatever its abstraction encloses;
          one with a declaration encloses other slots only if they do not
          mention it, as [s] in [∀x ∈ s. P]. *)
}

type expansion =
  | Term of term_notation
  | Type of typ
  | Equations of equation list
      (** A translation: the first equation matching the arguments gives the
          meaning, and printing inverts each equation. *)
  | Production of string
      (** Not notation for a term, but a production of the category named:
          the syntax it reads means what a translation matching it says. *)
  | Cases of string * string list
      (** Case analysis: [case s of C x ⇒ b | …], over the constructors
          named, means the combinator applied to one function of each
          constructor's fields per constructor, in the order given, and then
          to [s]. It has no pattern of its own, and no source declaration:
          the datatype package declares one for each datatype's derived
          eliminator. *)
  | Pattern of { category : string; body : string; template : term }
      (** A pattern, a production of the core [binder] category, which
          binds wherever a variable is bound, or of a category of patterns
          that a pattern's category slot reads: abstracting the named body
          over the pattern means the template, which abstracts the body
          over each of the pattern's binder and category slots once, as
          [(a, b)] binding [body] means [uncurry (λa b. body)]. A binder
          slot accepts a variable or a pattern of [binder] in turn, and a
          category slot a pattern of its category. *)

(** Whether a declaration is read, printed, or both. *)
type mode = Both | Input | Output

type t = private {
  name : Ident.t;
  pattern : item list;
  precedence : int;
  expansion : expansion;
  mode : mode;
      (** An input declaration is read and never printed; an output one is
          printed, when its display reads back, and never read. *)
  breaks : int list;
      (** The positions in the pattern, counted in items, where a long
          display may break its line. Without any, it may break after each
          literal. *)
  glued : int list;
      (** The positions in the pattern, counted in items, of the literals
          written against the item before them, with no space, as the [\[]
          of [f\[A\]]. A glued literal is read only where it touches an
          operand before it, or the literal of its own pattern before it,
          as the [hash] of [e.hash] touches the [.]; a construct opening with the same spelling, as
          the list [\[x\]] does, then cannot open touching one, so [f \[x\]]
          applies [f] to a list. It prints glued. *)
  preferred : bool;
      (** Whether the declaration is preferred: where a fragment has several
          well-typed readings that mean different things and exactly one of
          those meanings is read through a preferred declaration, that
          meaning is taken, both when reading and when deciding whether a
          display reads back. *)
  origin : Source.range option;
      (** Where the declaration was written, when it was read from a source. *)
}

val application_precedence : int

val atom_precedence : int

val relation_precedence : int
(** The precedence of the logic's relations, 6, at which its equality is
    declared, as are [≤], [∈] and an operator in backticks: notation looser
    than it connects propositions, and notation tighter than it is an
    operation on what relations relate. *)

exception Invalid of { item : int option; message : string }
(** A declaration {!make} rejects: why, naming the declaration, and the index
    in the pattern of the item at fault, when one is. *)

val term_template : t -> term option
(** The template of a term notation. *)

val template_head : t -> string option
(** The constant at the head of a term notation's template, which the head of
    every term it matches is; [None] when the template could match a term
    of any head, as a variable-headed application or a numeral may, and for
    a notation that is not a term notation. *)

val template_constants : t -> int
(** How many constants a term notation's template writes, canonical or
    captured: one for [¬p], two for [a ≠ b], which writes [¬(a = b)], and
    none for a notation that is not a term notation. A notation writing more
    of a term than another writes more of its constants. *)

val type_template : t -> typ option
(** The template of a type notation. *)

val translation_equations : t -> equation list option
(** The equations of a translated notation. *)

val production_category : t -> string option
(** The syntax category a production belongs to. *)

val case_constructors : t -> (string * string list) option
(** The combinator and constructors of a case analysis. *)

val pattern_parts : t -> (string * string * term) option
(** The category, body slot and template of a pattern production. *)

val is_type_notation : t -> bool
(** Whether a notation writes a type. *)

val is_translation : t -> bool
(** Whether a notation is translated by equations. *)

val is_term_or_translation : t -> bool
(** Whether a notation writes a term, by a template or by equations. *)

val juxtaposition : t -> bool
(** Whether a notation writing a term reads no token of its own: a
    translation of slots alone, one of them a category's, as an
    application [f x y] of a programming language is written. Juxtaposition
    already means application, so such a notation is declared only in a
    bundle, and read only where the bundle is included. *)

val is_pattern : t -> bool
(** Whether a notation is a pattern production. *)

val is_cases : t -> bool
(** Whether a notation is a case analysis. *)

val syntax_category : t -> string option
(** The syntax category a production or pattern production inhabits. *)

val term_expansion : ?operator:term -> ?scope:(string * string list) list -> term -> expansion
(** A term expansion; by default it has no operator and declares no scopes. *)

val operator : t -> term option
(** The operator of a term notation, if it has one. *)

val operator_literals : t -> spellings list
(** The literals an operator is written with: the first run of consecutive
    literals in the pattern, as [UNION] [ALL] of [a UNION ALL b], or the
    [∀] of a binder's [∀x. P]. *)

val infix_operands : t -> ((string * int) * (string * int)) option
(** The left and right operand slots, each with its precedence, of a term
    notation whose pattern is an operator between two argument slots,
    [x ⊕ y] with one or more literals for [⊕], however it was declared. Such
    a notation is an infix operator: it has operator sections with a
    placeholder operand. *)

val prefix_operand : t -> (string * int) option
(** The operand slot, with its precedence, of a term notation whose pattern
    is an operator before one argument slot, [⊖ x] with one or more literals
    for [⊖], however it was declared: a prefix operator, as [¬p] and [-x]
    are. *)

val scope : t -> (string * string list) list
(** The scopes a term notation declares; any other declares none. *)

val make : ?mode:mode -> ?breaks:int list -> ?glued:int list -> ?preferred:bool -> name:Ident.t -> pattern:item list -> precedence:int -> expansion:expansion -> unit -> t
(** Validate slot names, precedences, literal tokens and expansion bounds.
    A literal containing a backtick is one name between backticks, as
    [`coprime`] ({!Lexer.backticked}).
    Abstractions must use a declared binder slot. Only the bodies of the
    abstractions labelled by a binder lie in its scope. Every slot must be
    used. A term's binder may label several abstractions, none inside
    another, and a pattern's template abstracts over each binder once; an
    argument may be used several times, and is then decoded once.
    A [Binders] slot must be the only binder slot, and the pattern must end
    with an argument slot, through which the notation iterates.
    Type expansions contain only constructor applications, argument slots
    and binary numerals; term binder and sequence slots are forbidden in type
    notation, and a numeral slot is used only by a binary numeral. A
    character slot is used only by a scalar, and a binary numeral spells it
    only within that scalar's positive template; a string slot is used only
    by a fold over its characters, whose element alone may spell, as a
    scalar, the character it stands for.
    A sequence slot accepts zero or more expressions separated by its literal;
    [Fold (cons, nil, slot)] expands it as a right fold through term templates.
    At least one literal, numeral, character or string slot is required,
    preventing empty or unary grammar cycles, except in a translation of
    two or more slots, one of them a category's ({!juxtaposition}), each of
    which reads a nonempty term or production.
    Parentheses and braces pair within the pattern and have no alternative
    spellings, since the outer syntax delimits terms by them
    ({!Keywords.bracket}); square brackets may be unpaired.
    An operator is a closed template. A declared scope names argument
    slots, each placed only under its binder's abstraction. Both belong to
    term notation, whose expansion holds them.
    A production or a translation has only literals, argument slots and
    category slots; only they have category
    slots. An equation takes a variable or, at a category slot, a production
    for each argument slot, binds each variable once, and passes variables
    to its calls, none of which is the whole of its body. The productions
    named and the calls' arities are checked where the declarations in scope
    are known.
    Invalid declarations raise {!Invalid}. *)

val spelling : unicode:bool -> spellings -> string
(** The spelling a display prints in the given character set. *)

val ascii : spellings -> bool
(** Whether a literal can be printed in ASCII. *)

val exposed : t -> (string * string) list
(** The pairs of a binder slot with a declared scope and an argument slot
    outside it that the expansion nevertheless places under the binder, as
    [s] is under [x] in [∀x. x ∈ s ⇒ P], and under each earlier binder of an
    iterated notation. Such an argument must not mention the bound variable. *)

val type_numeral : split:('a -> (string * 'a list) option) -> base:string -> double:string -> successor:string -> 'a -> string option
(** The inverse of {!Type_binary}: the decimal numeral of a type that is a
    chain of [double] and [successor] applications ending in [base], of at
    least one application, and otherwise [None]. [split] takes a type to its
    constructor and arguments, and a type variable to [None]. Any length of chain is read. *)

val bits : string -> bool list
(** The binary digits of a decimal numeral, most significant first, without
    leading zeros: [[]] for 0. *)

val decimal : bool list -> string
(** The decimal numeral of binary digits, most significant first. *)

val equal : t -> t -> bool
(** Whether two declarations are the same: captured terms are compared up to
    alpha-equivalence, never structurally, and origins by
    {!Source.same_extent}, at any version of their source. *)

val locate : Source.range -> t -> t
(** Record where a declaration was written. *)

val readable : t -> t
(** The declaration read as well as printed: an output declaration made
    readable, so that a display using it can be checked by reading it back. *)

val iteration : t -> (string * string) option
(** The [Binders] slot and the final argument slot it iterates through. *)

val quantified : t -> (string * term) option
(** The [Binders] slot of a pattern that does not end with an argument
    slot, and the closed quantifier its template applies to the slot's one
    abstraction: several binders nest that application, so
    [{(x, y) | x y. P}] binds [x] and [y] by [∃x. ∃y. …] within one set,
    where an iterated notation would nest the whole notation. *)

val calls : t -> string list
(** The notation a translation's equations call. *)

val constants : t -> string list
(** Canonical constants to validate against the registration signature. *)

val captures : t -> Kernel.term list
(** Declaration-site terms to validate against the signature and owning
    context. Global bundles require captures whose only free variables are
    generic class dictionaries ([Dictionary.generic]), which each use
    resolves at its own type; locale bundles also permit their fixed
    parameters. *)

val map_captures : (Kernel.term -> Kernel.term) -> t -> t
(** Transform locale-scoped captures, preserving independent constant schemes,
    slots and binding structure.
    The caller must validate the result's signature and context. *)

val type_constructors : t -> (string * int) list
(** Canonical type constructors and their arities in a type expansion. *)
