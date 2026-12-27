(** What a parse and a print need to know about the classes in scope.

    This is deliberately thin. It holds kernel types and names only, because
    it travels inside {!Syntax_context.t}, which every parser and printer
    sees; the declaration packages' own richer values would reach back
    through {!Environment} and close a cycle. The theory keeps those beside
    its facts instead.

    Resolution reads this together with the signature: an instance is found
    by its class and the head constructor of the type, and what dictionaries
    it needs in turn is read off the declared constant's type. No cache or
    source range is retained: an editor reuses an unchanged
    command prefix only while the registry is a pure function of the
    declarations before it. *)

open Kernel

(** A declared class. [ty] is the class at its own parameter, [C α], and the
    superclasses are paired with the coercion constant that extracts each.
    Built only by {!make}. *)
type t = private {
  name : Ident.t;
  parameter : simple_type;
  ty : simple_type;
  superclasses : (Ident.t * Ident.t) list;
  methods : Ident.t list;
}

val make :
  name:Ident.t -> parameter:simple_type -> ty:simple_type -> superclasses:(Ident.t * Ident.t) list ->
  methods:Ident.t list -> t
(** A class entry, checked for the agreements resolution relies on: the
    parameter is a type variable, [ty] is a type constructor applied to it
    alone, and no superclass or method is named twice. A breach is a bug in
    the package that builds the entry, and is reported with
    [Invalid_argument]. *)

(** A declared instance. [ty] is the type of [name] as declared: a ground
    instance is an element of the class, and a parametric one a function from
    the dictionaries of its context. [head = None] denotes a generic
    conversion at a type variable; [Some head] denotes a constructor instance,
    either at the constructor applied to distinct type variables or at one
    closed type it heads, as [prime_dimension 5] is at the type numeral
    [double_successor (double unit)]. A class has instances at closed types
    headed by a constructor or at the constructor itself, never both.
    [unfoldings] are the instance's own equations, each method and
    superclass coercion at it rewritten to the operation the instance
    supplies, [⊢ ∀ds. m (name ds) = t], as the class package proved them: a
    package computing with a class operation at a carrier reaches its
    meaning through them, without naming the theory that declares it. *)
type instance = { name : Ident.t; type_class : Ident.t; head : string option; ty : simple_type; unfoldings : thm list }

type state
(** Immutable metadata for a signature. *)

val empty : state

val classes : state -> (Ident.t * t) list

val find : state -> Ident.t -> t option

val find_spelt : state -> string -> t option
(** The class whose qualified name is spelt so, as a kernel type
    constructor's name is: a spelling that is no identifier names no class,
    so it needs no parse. *)

val type_class : state -> Ident.t -> t
(** The named class, failing legibly if it is not declared. *)

val is_dictionary : t -> simple_type -> bool
(** Whether a type is the class's dictionary type at some carrier: an
    application of the class's own type constructor, recognised by its
    kernel identity. *)

val instances : state -> (string * instance) list

val find_instance : state -> type_class:Ident.t -> head:string -> instance option
(** The canonical instance at a head constructor, if it is visible. *)

val is_closed : instance -> bool
(** Whether an instance is declared at a closed compound type. *)

val find_at : state -> type_class:Ident.t -> simple_type -> instance option
(** The visible instance at a type: the one declared at that closed type, or
    else the one declared at its head constructor. *)

val hidden_at : state -> type_class:Ident.t -> simple_type -> instance option
(** The instance {!find_at} would find in the loaded ancestry when none is
    visible here, so a diagnostic can name the import it needs. *)

val closed_at_head : state -> type_class:Ident.t -> head:string -> bool
(** Whether the loaded ancestry declares an instance of the class at a
    closed compound type headed by the constructor [head], visible here or
    not: a type with that head and open arguments may yet become its type,
    though {!find_at} finds it only at that closed type. *)

val known_instances : state -> (string * instance) list
(** Every instance declared in the loaded ancestry, including those that no
    import makes visible here. *)

val generic_instances : state -> type_class:Ident.t -> instance list
(** Conditional conversions at any carrier, in stable declaration-name order.
    Resolution must check their context and reject competing successful
    conversions; these are not superclass coercions. *)

val dictionaries : state -> string -> Ident.t list
(** The classes of a constant's leading dictionary arguments, in order, and
    the empty list for an ordinary constant. Methods, superclass coercions
    and class-constrained definitions all appear here, so one lookup answers
    both the elaborator's question and the printer's. *)

val superclass_closure : state -> Ident.t list -> Ident.t list
(** A sort, normalised: the named classes together with every superclass
    they reach, without repetition and in canonical name order. Sorts are
    compared after normalisation, so [{order}] and [{order, preorder}] are
    one sort whenever [order] extends [preorder]. *)

type coercion = Unreachable | Unique of Ident.t list
(** Whether a superclass dictionary is absent or has a canonical certified
    route. A route lists projections in application order, starting at the
    source dictionary; an empty route is identity. Multiple inheritance routes
    denote the same dictionary by the class's coherence laws. *)

val coercion : state -> from:Ident.t -> into:Ident.t -> coercion
(** The canonical path among superclass projections. The class package must
    enforce equality of shared ancestor dictionaries before registration. *)

val compare_routes : Ident.t list -> Ident.t list -> int
(** Shortest route first, breaking ties by qualified projection names. *)

val register : state -> t -> state

val register_instance : state -> instance -> state
(** Fails when the loaded ancestry already declares an instance of that class
    and head, or of that class and closed type, whether or not it is visible:
    a private import does not lift coherence. Fails too when the instance
    overlaps one at a closed type it heads, or at its closed type's head. *)

val register_dictionaries : state -> Ident.t -> Ident.t list -> state
(** Record that a constant takes the given classes' dictionaries as its
    leading arguments. *)

val merge : ?whole:state list -> state list -> state
(** Join metadata from imports without redeclaring any kernel symbol.
    Conflicting meanings at one name are refused with
    {!Context_merge.Conflict}, naming both instance constants, and so are
    overlapping instances that two imports declare;
    agreeing ones coalesce, so the result does not depend on import order.
    What {!difference} keeps whole, the classes, the known instances and the
    dictionary-taking constants, is joined from [whole] alone, by default
    every state: the caller guarantees that [whole]'s contain every state's,
    or joins the result with a registry whose do. An empty [whole] so joins
    the instances alone, each state's once. *)

val difference : state -> state -> state
(** The first state with only the instances that the second, which it
    extends, does not register. A class is the type of its dictionaries and
    its methods are constants, so the classes and the dictionary-taking
    constants describe kernel declarations and stay whole: a class reached
    through a superclass keeps its own superclasses. The {!known_instances}
    stay whole too. *)

val same_instances : state -> state -> bool
(** Whether two states register the same instances, by key and alike, their
    equations compared structurally ({!Syntax.compare_thm}). *)

val same_whole : state -> state -> bool
(** Whether two states hold the same classes, known instances and
    dictionary-taking constants, by name: what {!difference} keeps whole. *)
