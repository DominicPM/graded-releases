(** Which dictionary a class constraint denotes.

    A class is a type and a constraint is a term parameter, so a method
    applied to nothing in the source is a method applied to a dictionary in
    the term. This module decides which one, and it is the {e only} place
    that decides: the elaborator inserts what {!resolve} returns and the
    printer suppresses exactly what {!resolve} returns, so the two cannot
    disagree about which arguments are dictionaries. Were they to disagree
    the failure would be visible rather than silent — the printer checks its
    output by reading it back — but it would spoil every printed goal, which
    is why there is one answer and not two.

    Resolution is a function of the declarations in scope and nothing else.
    Nothing is memoised and no source range is stored, so an editor may reuse
    an unchanged prefix of a document without a stale answer surviving into
    the next run.

    Coherence is a front-end property. Two dictionaries at one type are both
    perfectly good terms; this only says which one is canonical, and says so
    the same way twice. *)

open Kernel

val class_of : Syntax_context.t -> simple_type -> Ident.t option
(** The class a type is, when it is one. A class's type constructor carries
    the class's own name, so this is a registry lookup on the head. A kernel
    name that is not an identifier of the surface language is no class. *)

val arguments : Syntax_context.t -> string -> Ident.t list
(** The classes of a constant's leading dictionary arguments, in order, and
    the empty list for an ordinary constant. Methods, superclass coercions
    and class-constrained definitions all answer here. *)

val resolve : ?coherent_parents:bool -> Syntax_context.t -> scope:(string * simple_type) list -> simple_type ->
  (term, string) result
(** The canonical dictionary of a class type, or why there is none.

    Every variable of [scope] that already carries a dictionary of that
    class or of a subclass at the type itself is a candidate, the
    superclass coercions being applied to reach it. At a type constructor
    such a candidate comes before every instance, visible or not: a
    dictionary fixed at a compound type, such as [M : field (ℕ → bool)],
    is what the source means there, whichever instances the imports make
    visible. Otherwise the instance declared for the constructor is used,
    and its own context is resolved in turn. The candidates' position in
    [scope] confers no preference: they must agree. A variable carrying the
    class exactly is preferred to one reached by coercion, so a scope
    holding both an order and a preorder on the same type is not
    ambiguous. Shared ancestors within a single dictionary
    agree by the class's checked coherence laws; unrelated dictionaries do
    not. Neither do the dictionaries a sort such as [{total, decided}]
    introduces in themselves, but a statement taking them also takes the
    premises {!coherence} gives, so where every candidate is such a
    dictionary the canonical route is taken, as a class declaration's
    parents are. The [coherent_parents] option is reserved for parsing class
    laws: the class package subsequently requires equality of their parent
    routes.
    An explicit exact
    dictionary still takes precedence over every superclass route. A class
    registry that disagrees with the signature is reported as [Error] too,
    never raised. Conditional variable-head instances are tried only when no
    constructor instance or in-scope superclass route is available. Their
    prerequisites must resolve, recursive goals are cycle-checked, and
    distinct successful conversions are an ambiguity, not a preference. *)

val coherence : Syntax_context.t -> term list -> term list
(** The premises under which the dictionaries a sort introduced, among the
    given variables, agree: for each type variable and each ancestor class
    two or more of them reach, an equation of each route {!resolve} does
    not take with the one it does, oriented towards it, as the class package
    states the coherence laws of a class with these classes as parents.
    [{total, decided}] at [α] reaches [preorder] twice, so a statement
    constrained by it assumes that the two preorders are one. Empty when no
    two of them share an ancestor. *)

val requirements : Syntax_context.t -> simple_type -> ((Ident.t * simple_type) list, string) result
(** The class constraints on type variables under which {!resolve} finds a
    dictionary of a class type: resolution as {!resolve} performs it at
    type constructors, recording a constraint wherever it reaches a type
    variable instead of looking one up in a scope. [eq (list α)] requires
    [eq α], and [eq (ι → κ)] requires whatever the instance at functions
    asks of [ι] and [κ]. Each constraint is listed once, in the order
    reached. A type constructor with no instance, visible or generic, is
    reported as {!resolve} reports it. *)

(** How a class type may be given a dictionary ({!satisfiable}): by the
    instances visible here, only by some instance the ancestry declares but
    no import makes visible, or not at all. *)
type satisfiability = Visible | Hidden_only | Impossible

val satisfiable :
  ?determined:(string -> bool) -> Syntax_context.t -> scope:(string * simple_type) list -> simple_type -> satisfiability
(** Whether some scope could give a class type a dictionary: [Impossible]
    only when neither [scope] nor the instances in scope can supply it at
    any type the type's variables could become, as when no variable of
    [scope] carries the class at that carrier, no instance of the class is
    declared at its head constructor and no conditional instance applies.
    The type variables [determined] names, by default none, are those
    nothing will solve, as a written or fixed type variable is: one of
    them stays the variable it is, so only [scope] or an instance at every
    type can supply the class there, as {!resolve} would. Any other type
    variable is [Visible], since a scope may carry a dictionary for it, and
    so is a type whose head constructor carries an instance declared at a
    closed compound type while an undetermined variable remains among its
    arguments, since solving it may yet give that type. A type is [Hidden_only] when
    every way to supply it rests on an instance that is declared but not
    visible, at the type itself or at a type a conditional instance asks
    for: the missing import is what such a dictionary reports, and a
    reading resting on it gives way to one that does not. *)

val hidden_route : Syntax_context.t -> term -> string option
(** The diagnostic for a term holding a dictionary that reaches an instance
    through superclass projections which the ancestry declares but no import
    makes visible here, as [super_marked framed_colour] does when the
    [marked] instance at the same type is not visible. It is the diagnostic
    {!resolve} gives for a hidden instance it is asked for directly: the
    instance is named, and so is the theory to import. Such a dictionary
    has no equation relating it to the instances in scope, so two terms
    differing only in it cannot be shown equal. [None] when every instance
    the term's projections lead to is visible. *)

val generic : Syntax_context.t -> term -> bool
(** Whether a term is a generic dictionary: a variable of a class type that
    an interpretation generalised over and left free in what it exports, a
    notation's captured term or a definition's value, to be resolved afresh
    wherever that is used. Its name is one no source text can spell. *)

val generalise : term -> term
(** The generic dictionary standing for a dictionary variable. *)

val holes : Syntax_context.t -> term -> term * term list
(** A term with each maximal subterm that is a dictionary built only from
    generic dictionaries, such as a superclass coercion of one, replaced by
    a fresh variable of its class type, and those variables, in order of
    first occurrence. At a use, each hole is the canonical dictionary of its
    class at the type it is used at, as {!resolve} gives it, so that a
    capture used at an instance names the instance's own dictionaries
    rather than coercions of a more specific one. *)

val element : Syntax_context.t -> scope:(string * simple_type) list -> simple_type -> term option
(** An element of a type from the classes in scope: a method whose type is
    its class's parameter, such as [0], applied to the canonical dictionary
    {!resolve} gives the class at that type, or [None] where no class with
    such a method has one. *)

val coherent : Syntax_context.t -> term -> term -> bool
(** Whether two dictionaries denote the same one by coherence: they are of
    one class type and either alpha-equivalent or both built from instance
    constants, superclass coercions and dictionary variables, with the same
    variables at their leaves. An instance's superclass dictionaries are the
    instances at its type, and the routes through a class's superclasses
    agree by its coherence laws, so such dictionaries differ only in the path
    taken; dictionaries with different variables at their leaves, or built
    from anything else, are told apart. Generic conversions are kept explicit:
    common source leaves alone do not prove their constructed dictionaries equal. *)

val equal_up_to_coherence : Syntax_context.t -> term -> term -> bool
(** Alpha-equivalence of terms in which the dictionary arguments of
    dictionary-taking constants are compared by {!coherent}. The printer
    reads a display back and accepts it by this comparison, since a
    suppressed dictionary is read back as the canonical one. *)
