(** The concrete syntax that the parser and the printer share: the notation
    declarations in force, each a {!Mixfix.t}. The logic's own connectives,
    binders and type arrow are declarations like any other, installed by
    {!Logical_syntax}, so a module declaring new constants gives them notation
    in exactly the way the logic does, and reading and printing both follow.
    The table is an immutable snapshot. Tables of the same declarations and
    activations are one object, however each was built, and tables that
    differ share the storage of what they have in common ({!Shared_table}):
    the tables of a library's theories, each joined afresh from what its
    imports export, take little more than one. So a table's physical
    identity is the key by which caches find what they prepared for it. *)
type t

val empty : t
(** No notation at all: only the fixed core of the grammar is readable. *)

val mixfixes : t -> Mixfix.t list
(** Declarations in canonical name order. Competing productions are retained
    for type-directed disambiguation, irrespective of import order. *)

val find : t -> string -> Mixfix.t option
(** The declaration with this canonical name, in scope or not. *)

val add_mixfix : t -> Mixfix.t -> t
(** Register a validated declaration, refusing a duplicate canonical name
    with {!Refusal.Refused}. *)

val add_mixfixes : t -> Mixfix.t list -> t
(** Register validated declarations, rejecting duplicate canonical names, as
    {!add_mixfix} would one after another. *)

val map_origins : (Source.range -> Source.range) -> t -> t
(** Relocate each declaration's origin after a source edit. A table none of
    whose origins [relocate] changes, returning the very range, is returned
    itself, so it keeps its compiled grammar. *)

val activate_mixfix : t -> Mixfix.t -> t
(** Include a bundle's notation regardless of its declaring namespace.
    Repeating an identical activation is harmless; a conflicting definition
    is refused with {!Refusal.Refused}. Activation belongs to this immutable
    syntax snapshot. *)

val activate_mixfixes : t -> Mixfix.t list -> t
(** Include several declarations, as {!activate_mixfix} would one after
    another. *)

val in_scope : Namespace.t -> t -> t
(** Select notation from the current namespace, its parents and explicit
    opens, together with every activated declaration and every case
    analysis, which its constructors select, less those the scope hides. *)

val proximity : Namespace.t -> Mixfix.t -> int
(** How near a declaration is to a scope: 0 when it is declared in the
    scope's namespace or one enclosing it, 1 in an opened namespace, and 2
    when it is only activated from elsewhere, as the logic's own notation is.
    Of two declarations that display something equally well, the nearer is
    printed, so a theory may give an operator of the logic a notation of its
    own. *)

val readable : t -> t
(** Every declaration read, output ones included: the table a display is
    checked against when it is read back. *)

val literals : t -> string list
(** Every spelling of every literal token of the declarations, in order: a
    fresh list on each call. Readers lex with the prepared spellings of
    {!Math_syntax.lexicon}, which is built from this list once per table. *)

val is_literal : t -> string -> bool
(** Whether a spelling is one of {!literals}, which are kept as a set for the
    tables used last, so that asking costs a lookup. *)

val merge : t list -> t
(** Merge imported syntax, rejecting conflicting declarations of one name. *)

val difference : t -> t -> t
(** The declarations and activations of the first table absent from the
    second, which it extends. *)

val same_declarations : t -> t -> bool
(** Whether two tables declare the same notations by canonical name, each
    alike ({!Mixfix.equal}), and activate the same names. *)

(** {1 Type variables} *)

(** The [i]th type variable name: [α], [β], [γ], and so on, skipping [λ],
    which writes abstraction, and [ο], which looks like Latin [o]; past [ω]
    the letters start again with a
    subscript counting the rounds, [α₁], [β₁], …, [ω₁], [α₂], and so on, each
    of which the lexer reads as one type variable.
    Parsing names the type variables it leaves unconstrained in this way,
    and a datatype's parameters are declared with these names. *)
val type_variable : int -> string

(** The lowercase Greek letters without [λ] and [ο], in the order
    {!type_variable} names type variables. The lexer reads every lowercase
    Greek letter but [λ] as a type variable, these and [ο] and the final
    sigma [ς] too; a name is never printed with either. *)
val greek : string list
