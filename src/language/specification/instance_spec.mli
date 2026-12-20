(** An instance presentation, before any logical declaration. Constructing
    this value declares nothing and proves nothing. *)

(** A binding: the class's method or superclass, and the operation or
    dictionary supplied for it. *)
type binding = { name : Ident.t; value : Kernel.term }

type t = {
  name : Ident.t;
  type_class : Ident.t;
  head : Kernel.simple_type;
  context : Kernel.term list;
  superclasses : binding list;
  methods : binding list;
}
(** [name] is the constant the instance becomes; the caller chooses it, since
    only it knows the namespace the declaration sits in.

    [head] is a type constructor applied to distinct variables, including a
    ground type such as [nat]; a closed type, with no type variables, such
    as the type numeral [double_successor (double unit)], with no context;
    or a type variable constrained by a nonempty class context at that same
    variable. A constructor applied to compound types and type variables
    together is refused. Generic conversions are resolved with cycle
    detection and do not override concrete instances or dictionaries
    already in scope.

    [context] holds the dictionary variables the bindings may mention, in the
    order they become arguments of the declared constant; a ground instance
    has none, and an instance at [list α] constrained by the same class at
    [α] has one. Every method and superclass of the class must be bound
    exactly once, which the package checks against the class it knows. *)

val check : t -> unit
(** Validate the presentation, refusing it with {!Refusal.Refused} and a legible message. The
    package calls this before declaring anything, so that a malformed
    instance is reported in its own terms. *)

val head_constructor : t -> string option
(** The head constructor, or [None] for a class-context conversion at a type
    variable. *)

val dictionary_name : type_class:Ident.t -> string -> string
(** The name of the dictionary variable a constraint of [type_class] on a
    type variable becomes: one name for each class and variable, so that
    the same constraint written twice asks for the same dictionary. A type
    variable is spelled in ASCII: a Greek letter by its position among the
    lowercase Greek letters without [λ] and [ς], [α] as [a] up to [ω] as
    [w]; any other ASCII name as it is unless it is one of those letters or
    starts with [t_], which are escaped by the prefix [t_]; and any other
    name as [t_] followed by its bytes in hexadecimal. The spelling is
    injective, so constraints at two type variables never share a name. *)

val default_name : Namespace.t -> type_class:Ident.t -> head:Kernel.simple_type -> context:Ident.t list -> Ident.t
(** The name an instance declaration gives its instance, in the namespace
    [scope]: the class's name and the head's type constructor, as [eq_list];
    at a closed type, every constructor of the head in order, which their
    arities make unambiguous; and at a type variable, [of_] and the classes
    of the [context], as [eq_of_finite_index]. Derived instances are named
    by the same rule as written ones. A type-variable head with no context
    has no name, and is refused with {!Refusal.Refused}. *)
