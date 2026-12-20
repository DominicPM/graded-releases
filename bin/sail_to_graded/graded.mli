(** Graded terms, patterns and their layout.

    The translator builds Graded syntax as a tree and prints it here, so
    that parenthesisation follows the precedences of the library's notation
    and long terms are broken the way the library's hand-written theories
    break them: a chain of [let] bindings one to a line, the branches of an
    [if] and the arms of a [case] on lines of their own, and long
    applications continued two spaces further in. *)

(** How an infix operator groups with itself. *)
type associativity = Left | Right | Neither

(** An infix operator: its symbol, its precedence in the library's notation
    table, and its associativity. *)
type operator = { symbol : string; precedence : int; associativity : associativity }

(** A pattern of a [let], a [case] arm or a function equation. *)
type pattern =
  | Variable of string
  | Wildcard
  | Tuple_pattern of pattern list
  | Constructor_pattern of string * pattern list
  | List_nil_pattern
  | List_cons_pattern of pattern * pattern
  | Literal_pattern of string
  | Alternatives of pattern list  (** [(p | q | …)], tried from left to right *)

(** A term. [Name] is a variable or a constant of the translation, already
    in its Graded spelling; [Literal] a numeral, truth value or [()]. *)
type term =
  | Name of string
  | Library of string
      (** a declaration of the library, by its role in the binding table
          ({!Library}), printed as the table names it. A role bound to a
          notation template stays a role in the tree and is printed only
          applied, [Apply (Library role, arguments)], as the template with
          the arguments in its slots: an atomic term, whose arguments are
          written at the loosest level, against its delimiters, as the
          prover prints such notation. Applying it to a number of
          arguments other than its slots, or printing it unapplied, is an
          error. *)
  | Literal of string
  | Apply of term * term list
  | Infix of operator * term * term
  | Prefix of string * int * term  (** a prefix operator and its precedence *)
  | Tuple of term list
  | List of term list
  | If of term * term * term
  | Let of pattern * term * term  (** [let p = e in t] *)
  | Bind of pattern * term * term  (** [let p ← m in t] *)
  | Sequence of term * term  (** [m ≫ t] *)
  | Case of term * (pattern * term) list
  | Ascription of term * string  (** [(t : τ)] *)
  | Subrange of term * term * term  (** [x[hi : lo]] *)
  | Subrange_update of term * term * term * term  (** [x[hi : lo := v]] *)
  | Bit_read of term * term  (** [x[i]], a digit as a truth value *)
  | Bit_update of term * term * term  (** [x[i := b]], with [b] a truth value *)
  | Update of term * term * term  (** [f(i := x)] *)
  | Lambda of pattern list * term
  | Interval of term * term * bool
      (** the naturals from the first bound to the second, in increasing
          order: [[m ..< n]] up to but excluding [n], or with [true]
          [[m .. n]] up to and including it *)

(** The names a pattern binds. *)
val pattern_names : pattern -> string list

(** The names used as terms outside their binders. Names in pattern
    constructors and types in ascriptions are represented separately.
    Library roles are tracked by {!libraries}. *)
val free_names : term -> string list

(** The operators the translator emits. *)
val plus : operator

val minus : operator

val times : operator

val power : operator

val divide : operator

(** The division [/] of a field, as of rationals. *)
val fraction : operator

val modulo : operator

val equal : operator

(** The Boolean inequality test [≠?]. *)
val unequal : operator

val less : operator

val less_equal : operator

val conjunction : operator

val disjunction : operator

val bit_and : operator

val bit_or : operator

val bit_xor : operator

val shift_left : operator

val shift_right : operator

val arithmetic_shift_right : operator

val concatenation : operator

(** Right-associative list and string concatenation. *)
val list_append : operator

(** Composition of functions, [g ∘ f]. *)
val composition : operator

(** The text of a pattern. *)
val pattern : pattern -> string

(** A pattern in argument position, with parentheses around constructor
    applications. *)
val argument_pattern : pattern -> string

(** The lines of a term written at column [column] of a line whose width is
    at most [width] (default {!line_width}): the first line continues the line at
    [column], and every later line carries its own indentation. The term is
    parenthesised when its precedence is below [level] (default 0). The text
    that closes a line, a bracket or the [in] of a binding, counts in the
    width, so that no line is wider than [width] unless an atom is. *)
val layout : ?width:int -> ?level:int -> column:int -> term -> string list

(** A term on one line, parenthesised when its precedence is below
    [level]. *)
val flat : ?level:int -> term -> string

(** [flat_within columns ?level term] is [Some (flat ?level term)] when
    that text is at most [columns] columns wide, and [None] otherwise,
    found after writing no more of the term than [columns] columns, so
    that a long term costs only what a line holds. *)
val flat_within : int -> ?level:int -> term -> string option

(** The width of a text in columns: its number of UTF-8 code points. *)
val length : string -> int

(** The level at which a term is parenthesised unless it is atomic, for
    {!layout} of a term that stands in brackets of its own, whose closing
    bracket the layout then counts in the width. *)
val atomic : int

(** The width in columns, 100, within which the translator writes every
    line of a generated theory. *)
val line_width : int

(** [fill_words ?width ~first ~margin words] fills [words] into lines of at
    most [width] columns (default {!line_width}), each word separated from
    the one before it by a space. The first line begins with [first], and
    every later line with [margin]; neither is followed by a space, so the
    first word on a line is written straight after it. A word is moved to a
    new line when it would pass the width, and a word wider than a whole
    line takes a line of its own. At least one line is returned, which is
    [first] when there are no words. *)
val fill_words : ?width:int -> first:string -> margin:string -> string list -> string list

(** [declaration_head ?width keyword name t] is the head [keyword name : t
    where] of a declaration of type [t], with its newline. A head wider than
    [width] (default {!line_width}) is broken as the library breaks a long signature: the
    type on the lines below, four columns in, filled to the width and
    broken only after its outermost arrows and class constraint. *)
val declaration_head : ?width:int -> string -> string -> string -> string

(** The roles of the library declarations that a term uses, with
    [sequence] and [bind] for the notation [m ≫ t] and [let x ← m in t]. *)
val libraries : term -> string list

(** Visit the names and type ascriptions that the term renderer writes. *)
val iter_references : name:(string -> unit) -> ascription:(string -> unit) -> term -> unit
