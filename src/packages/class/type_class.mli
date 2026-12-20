(** Type classes, derived by conservative extension.

    A class is a {e type}: the comprehension of its operations record cut
    down to the bundles satisfying its laws. A constraint is therefore an
    extra term parameter rather than a hypothesis, and a class-generic
    statement stays hypothesis-free. Nothing here is axiomatic — the package
    calls only {!Structure.define_structure}, {!Subtype.define},
    {!Definition.define} and {!Specification.define}, so every declaration it
    makes is a composite of term definition, unique specification and
    comprehension.

    This rests on comprehension asking for no inhabitance witness. Ordinary
    HOL's type-definition rule demands one, so a type of orders would require
    an order on every type; that is why classes must be relativised there and
    need not be here. An unsatisfiable class is simply an empty type.

    Each instance is a separate constant with its own definition, so nothing
    is overloaded at the kernel level and the consistency questions raised by
    overloaded definitions do not arise. An instance's constant records the
    grade of the proof of its laws, and every later use inherits it: the
    system can say which instances are classical, and refuse one under a
    constructive bound.

    A class parameter is a type, not a type constructor, so classes such as
    [functor] and [monad] are inexpressible. Coherence is a front-end
    property and not a logical one: two dictionaries at one type are both
    perfectly good terms, and only the registry makes one of them canonical,
    so overlap makes elaboration ambiguous rather than the logic unsound. *)

open Kernel

(** An operation of the class: a method, or the coercion to a superclass.
    [constant] is the declared constant of type [C α → ty], and [unfold] its
    defining equation, kept because an instance's rules are derived from it. *)
type operation = private {
  name : Ident.t;
  ty : simple_type;
  field : Ident.t;
  constant : term;
  unfold : thm;
}

type t = private {
  name : Ident.t;
  parameter : simple_type;
  ty : simple_type;
  carrier : Subtype.t;
  operations_record : Structure.t;
  superclasses : operation list;
  methods : operation list;
  laws : (Ident.t * thm) list;
  coherence : thm list;
  (** Oriented equalities of inherited dictionaries, proved from membership. *)
  presentation : Type_class_spec.t;
}
(** [ty] is the class at its own parameter, [C α]. [superclasses] and
    [methods] are in field order, and each law is stated of the methods with
    a leading dictionary parameter and no hypotheses. *)

val restore_operation : name:Ident.t -> ty:simple_type -> field:Ident.t -> constant:term -> unfold:thm -> operation
(** The operation with exactly these parts, as a theory image recorded one. *)

val restore :
  name:Ident.t -> parameter:simple_type -> ty:simple_type -> carrier:Subtype.t -> operations_record:Structure.t ->
  superclasses:operation list -> methods:operation list -> laws:(Ident.t * thm) list -> coherence:thm list ->
  presentation:Type_class_spec.t -> t
(** The class with exactly these parts, as a theory image recorded one the
    package declared. *)

(** A declared instance. *)
type instance = private {
  name : Ident.t;
  type_class : Ident.t;
  head : string option;
  constant : term;
  defining : thm;
  unfoldings : thm list;
  laws : (Ident.t * thm) list;
}
(** [constant] takes the instance's context dictionaries as arguments, in the
    order the presentation gave them, and [unfoldings] rewrite each method at
    this instance to the operation the instance supplied.

    [laws] are the class's laws at this instance, under the same names: the
    generic law with this dictionary supplied and the methods reduced to the
    operations bound to them. They say nothing new, and exist because a
    generic law is conditional on a dictionary and so is not matched at a
    concrete type by first-order rewriting, whereas these are unconditional.
    A law inherited from a superclass mentions the dictionary the instance
    bound to it rather than the operations underneath, since only that
    superclass's own instance knows how to reduce those. *)

val operation : t -> Ident.t -> operation
(** The named method or superclass coercion. *)

val obligation : t -> Instance_spec.t -> term
(** The laws at the instance's head, with each operation replaced by the term
    the instance binds to it. This is what the user proves, and it mentions
    the user's own operations rather than the representation. *)

val dictionaries : Environment.t -> Ident.t -> Ident.t list
(** The classes of a constant's leading dictionary arguments, in order, and
    the empty list for an ordinary constant. The elaborator supplies these
    and the printer suppresses them again, through this one answer, so that
    the two cannot disagree about which arguments are dictionaries. *)

val declared_instance : Environment.t -> type_class:Ident.t -> head:string -> Ident.t option
(** The instance of a class at a head type constructor, if one is declared.
    Coherence is a front-end property: other dictionaries at that type are
    perfectly good terms, and this only says which one is canonical. *)

val sort : Environment.t -> Ident.t list -> Ident.t list
(** A sort, normalised by superclass closure, so that [{order}] and
    [{order, preorder}] are one sort whenever [order] extends [preorder]. *)

module type Package = sig
  val define : Environment.t -> superclasses:t list -> Type_class_spec.t -> t
  (** Declare a class. [superclasses] must be the classes the presentation
      names, in the same order; the caller resolves them, since only it knows
      what is in scope. Declarations are transactional. *)

  val dictionary_intro : t -> thm
  (** Lawful operations admit a dictionary with those projections. The
      operations are quantified in declaration order, superclasses first.
      The premise includes inherited coherence and is omitted for a class
      without laws. No instance is registered. *)

  val define_instance : Environment.t -> t -> Instance_spec.t -> thm -> instance
  (** Declare an instance, given a proof of {!obligation}. The theorem is
      checked against the obligation, so a proof of something else is refused
      rather than declared. *)
end

module Make (_ : Structure.Package) : Package
