(** Private metadata shared by datatype construction, equation construction
    and parsing. Public datatype records remain private to clients. *)
open Kernel

(** An argument of a constructor: a field of an existing type, the
    datatype itself at its declared parameters, or the datatype stored
    inside a certified container. *)
type arg = Field of simple_type | Rec | Nested of nesting

(** A nested argument of type [body], in which the type variable [hole]
    stands for the datatype: its certified container in [hole], the
    container's map with the generic laws the datatype package reasons with,
    and public map, universal predicate and membership with the laws that
    identify them with the container's. Built only by {!nesting}. *)
and nesting = private {
  body : simple_type;
  hole : simple_type;
  container : Container_certificate.t;
      (** The certified container of [body], with live parameter [hole]. *)
  mapping : term;
      (** The container's map, [(hole → target) → body → body[target/hole]]. *)
  target : simple_type;
      (** The target type variable of [mapping], distinct from [hole] and
          from the type variables of [body]. *)
  contents_map : thm;
      (** {!Container_map.contents_map} for [mapping]. *)
  injective : thm;  (** {!Container_map.injective} for [mapping]. *)
  lift : thm;  (** {!Container_map.lift} for [mapping]. *)
  injective_on : thm;
      (** {!Container_map.injective_on} for [mapping]: injectivity on the
          values a predicate holds of. *)
  lift_on : thm;
      (** {!Container_map.lift_on} for [mapping]: lifting through a
          function injective on the values a predicate holds of. *)
  related_map : thm;  (** {!Container_map.related_map} for [mapping]. *)
  map : term;
      (** The public map, a closed term of the type of [mapping] built
          from public constants. *)
  map_law : thm;  (** [⊢ ∀f value. map f value = mapping f value]. *)
  every : term;
      (** The public universal predicate, [(hole → prop) → body → prop]. *)
  every_law : thm;
      (** [⊢ ∀P value. every P value = Container_certificate.every c P value]. *)
  member : term;
      (** The public membership, [hole → body → prop]. *)
  member_law : thm;
      (** [⊢ ∀y value. member y value = Container_certificate.member c y value]. *)
  composition : thm;
      (** [⊢ ∀f g value. map g (map f value) = map (λx. g (f x)) value],
          beta-normal, at independent source, intermediate and target
          types: successive public maps are one map of the composite. *)
  identity : thm;
      (** [⊢ ∀value. map (λx. x) value = value], the public map at the hole
          on both sides. *)
  congruence : thm;
      (** [⊢ ∀f g value. (∀x. member x value ⇒ f x = g x) ⇒ map f value =
          map g value]: the public map depends only on the members. *)
  member_map : thm;
      (** [⊢ ∀f y value. member y (map f value) = (∃x. member x value ∧ y =
          f x)], the membership on the left at the target. *)
  every_member : thm;
      (** [⊢ ∀P value. every P value = (∀x. member x value ⇒ P x)]. *)
  member_equations : thm list;
      (** The membership at the constructors of the body, where the body is
          a registered datatype whose registered interface computes it:
          [⊢ ∀y args. member y (c args) = (d₁ ∨ … ∨ dₙ)] for a constructor
          [c], with a disjunct [y = a] for each field [a] of the hole and
          [member y l] for each field [l] of the body itself, in field
          order, or [⊥] for a constructor with neither. A constructor with
          another field that mentions the hole has none, and so has every
          constructor of any other body. *)
  paths : thm list;
      (** Rules computing an access path applied to an image of the
          public map, [⊢ ∀a b. fst (pair a b) = a] and its analogue for
          [snd]: with beta-reduction, they take [fst (map f u)] for a
          product to [f (fst u)], as applying [map f u] to [e] for a
          function space is [f (u e)]. *)
  equal_by : Container_interface_registry.operation option;
  compare_by : Container_interface_registry.operation option;
  total : Container_interface_registry.operation option;
      (** The optional operations of the container's registered interface,
          where the body is a registered datatype with the hole among its
          arguments, each at the body, the hole and the target, with its
          laws as registered. *)
  relation : (relation, string) result;
      (** The container's public relation lift, where its layer has one
          proved exact, with the laws the deriving handlers reason with;
          otherwise why it has none, as a clause to follow a colon. *)
}

(** A nested argument's public relation lift and its laws, each the
    container's own law stated through the public operations, beta-normal.
    A third element type, where a law needs one, is a type variable of its
    own, distinct from the hole, the target and the body's. *)
and relation = private {
  related : term;
      (** [(hole → target → prop) → body → body[target/hole] → prop], a
          closed term built from public constants. *)
  related_law : thm;
      (** [⊢ ∀R value other. related R value other = Container_certificate.related c R
          value other]. *)
  related_equality : thm;
      (** [⊢ ∀value other. related (λa b. a = b) value other = (value =
          other)], at the hole on both sides. *)
  related_converse : thm;
      (** [⊢ ∀R value other. related (λy x. R x y) other value = related R
          value other]. *)
  related_compose : thm;
      (** [⊢ ∀R S value middle other. related R value middle ⇒ related S
          middle other ⇒ related (λx z. ∃y. R x y ∧ S y z) value other]. *)
  related_member : thm;
      (** [⊢ ∀R value other x. related R value other ⇒ member x value ⇒
          ∃y. member y other ∧ R x y]. *)
  related_mono_member : thm;
      (** [⊢ ∀R S value other. (∀x y. member x value ⇒ member y other ⇒ R x
          y ⇒ S x y) ⇒ related R value other ⇒ related S value other]. *)
  related_map_left : thm;
      (** [⊢ ∀Q f value other. related Q (map f value) other = related (λx z.
          Q (f x) z) value other]. *)
  related_map_right : thm;
      (** [⊢ ∀Q f value other. related Q other (map f value) = related (λz x.
          Q z (f x)) other value]. *)
}

val argument_type : simple_type -> arg -> simple_type
(** [argument_type ty argument] is the type of [argument] in a constructor
    of the datatype [ty]: a field's own type, [ty] itself, or a nested
    argument's body with [ty] for its hole. *)

val relation :
  related:term -> related_law:thm -> related_equality:thm -> related_converse:thm -> related_compose:thm ->
  related_member:thm -> related_mono_member:thm -> related_map_left:thm -> related_map_right:thm -> relation
(** A relation lift with its laws, as {!nesting} then checks them. *)

val relation_laws : relation -> thm list
(** The laws of a relation lift, its own law first. *)

val nesting :
  equal_by:Container_interface_registry.operation option -> compare_by:Container_interface_registry.operation option ->
  total:Container_interface_registry.operation option -> relation:(relation, string) result -> container:Container_certificate.t -> mapping:term -> target:simple_type -> contents_map:thm -> injective:thm ->
  lift:thm -> injective_on:thm -> lift_on:thm -> related_map:thm -> map:term -> map_law:thm -> every:term -> every_law:thm -> member:term ->
  member_law:thm -> composition:thm -> identity:thm -> congruence:thm -> member_map:thm -> every_member:thm ->
  member_equations:thm list -> paths:thm list -> nesting
(** A nested argument, checked for the agreements the datatype package
    relies on: the container's parameter is a type variable, the hole, and
    its value type the body; the target is a type variable occurring in
    neither; every term, an optional operation's among them, has the type
    stated for it; and the composition,
    public, membership-equation and path laws are closed. A breach is a bug in
    the caller, reported with [Invalid_argument]. *)

val related : nesting -> element:simple_type -> term -> term -> term -> term
(** [related nesting ~element relation value other]: the container's lifted
    relation, {!Container_certificate.related}, between [value], a nested argument whose
    hole is [element], and [other], at the second argument type of
    [relation]. It is built in the hole and the target and then
    instantiated at both at once, as the container's laws are, so that
    their instances state it alike, whichever type variables the given
    types name. *)

(** A step of an access path: applying a stored function to an argument,
    or a projection of a product, a constant whose rule among the
    nesting's [paths] computes it, given at the rule's own type. *)
type step = Apply of term | Project of term

val path : nesting -> field:term -> term -> step list option
(** [path nesting ~field term]: the steps by which [term] is reached from
    the nested argument [field], first step first, as [u e] or [fst u];
    [Some []] for [field] itself and [None] for any other term. *)

val instantiate_nesting : (simple_type * type_variable) list -> nesting -> nesting
(** Instantiate the declared parameters in a nested argument. Substitutions
    for its hole and target are ignored, and the composition law's own type
    variables are renamed apart from the substitution's. *)

(** A constructor: its canonical name, its constant and its arguments in
    declared order. Built only by {!constructor}. *)
type constructor = private {
  name : Ident.t;
  constant : term;
  arguments : arg list;
}

(** A datatype's eliminator: the combinator that takes one function for each
    constructor, in declared order, and then the value, and its computation
    rules [⊢ ∀f1 ... fk args. combinator f1 ... fk (c_i args) = f_i args],
    one for each constructor in declared order. Built only by
    {!eliminator}. *)
type eliminator = private {
  combinator : term;
  equations : thm list;
}

(** The index of an enumeration, a datatype whose constructors take no
    arguments: the constant [index : T → ℕ] numbering the constructors in
    declared order from zero, its values [⊢ index c_i = i], one for each
    constructor in declared order, and [⊢ ∀x y. (index x = index y) = (x =
    y)]. Built only by {!enumeration}. *)
type enumeration = private {
  index : term;
  values : thm list;
  index_injective : thm;
}

(** Whether a datatype is an enumeration, and with it its distinctness. A
    datatype of [k] constructors has [k (k − 1)] rules, which the
    simplifier decides without the list. An enumeration has an index, its
    representation, and an indexed datatype the index its eliminator gives;
    either derives its distinctness from its index whenever it is asked for
    ({!distinct}), the indexed datatype keeping the list once proved. Any
    other datatype, as the numbers are, has its rules stated. Built only by
    {!enumeration_shape}, {!indexed_shape} and {!general_shape}. *)
type shape = private
  | Enumeration of { enumeration : enumeration; basis : Constructor_distinctness.t }
  | Indexed of { basis : Constructor_distinctness.t; distinct : thm list Deferred.t }
  | General of { distinct : thm list Deferred.t }

val enumeration_shape : enumeration -> Constructor_distinctness.t -> shape

val indexed_shape : Constructor_distinctness.t -> shape
(** A datatype that is no enumeration, with the basis of its distinctness. *)

val general_shape : thm list -> shape
(** A datatype that is no enumeration, with its distinctness rules. *)

(** The group a datatype was declared in together with others: the types
    of its sorts in declared order, each applied to the group's
    parameters, the datatype's own place among them, and the group's joint
    induction and recursion, as {!Datatype.group} states them. *)
type group = private { sorts : simple_type list; sort : int; mutual_induct : thm; mutual_recursion : thm }

val group : sorts:simple_type list -> sort:int -> mutual_induct:thm -> mutual_recursion:thm -> group
(** A group entry, of at least two sorts. *)

(** A datatype as equation compilation and pattern parsing see it: its type
    applied to its parameters, its constructors, their distinctness and
    injectivity rules, its induction, cases and recursion theorems, the
    result type variable of the recursion theorem, its eliminator and its
    {!shape}. Built only
    by {!make}. *)
type t = private {
  ty : simple_type;
  constructors : constructor list;
  shape : shape;
      (** Distinctness is read with {!distinct}, the index with
          {!as_enumeration}. *)
  injective : thm list;
  induct : thm;
  cases : thm;
  recursion : thm;
  result_ty : simple_type;
  eliminator : eliminator;
  group : group option;  (** The group of several it was declared in, if any. *)
}

val eliminator : combinator:term -> equations:thm list -> eliminator
(** An eliminator entry, checked by {!make} against the datatype it is
    given with. *)

val enumeration : index:term -> values:thm list -> index_injective:thm -> enumeration
(** An enumeration's index, checked by {!make} against the datatype it is
    given with. *)

val constructor : name:Ident.t -> constant:term -> arguments:arg list -> constructor
(** A constructor entry. A constant whose type has fewer arguments than
    are listed is a bug in the caller, reported with [Invalid_argument]. *)

val as_enumeration : t -> enumeration option
(** The index of an enumeration, if the datatype is one. *)

val distinct : t -> thm list
(** [⊢ ∀args args'. (c args = c' args') = ⊥] for each ordered pair of
    distinct constructors, proving them here for an enumeration, and on
    the first request for an indexed datatype; {!Refusal.Refused} when the
    laws of its basis do not compute its numbers. *)

(** How a reader that decides a datatype's distinctness without listing it
    meets it: the basis of an enumeration or an indexed datatype, from which
    each rule is proved where an equation of two constructions needs it, or
    the rules any other datatype states. *)
type distinctness = Derived of Constructor_distinctness.t | Stated of thm list

val distinctness : t -> distinctness
(** A datatype's {!distinctness}, deriving no rule of a basis. *)

val map_distinct : (thm -> thm) -> t -> shape
(** The datatype's shape with its distinctness rules each mapped by an
    instantiation of its parameters, as stated rules; an enumeration,
    which has no parameters, is unchanged. The map is suspended, so a
    lookup that only reads the constructors of an instance does not pay
    for its [k (k - 1)] rules. *)

val make :
  eliminator:eliminator -> ?group:group -> ty:simple_type -> constructors:constructor list -> shape:shape ->
  injective:thm list -> induct:thm -> cases:thm -> recursion:thm -> result_ty:simple_type -> unit -> t
(** A datatype entry, checked for the agreements its readers rely on: the
    constructor names are distinct, every constructor's constant returns
    [ty] once applied to its arguments, a recursive argument has type
    [ty], a field the type it is declared with and a nested argument its
    body with [ty] for its hole, there is one distinctness rule for each
    ordered pair of constructors, or else, for an enumeration, a derivation
    from its own index with the constructors nullary, or for an indexed
    datatype one for its own constructors, [result_ty] is a type
    variable independent of [ty], an eliminator is a constant with one
    equation for each constructor, and an index is a constant with one value
    for each constructor, none of which takes an argument. A breach is a bug in the package that builds the entry, and is
    reported with [Invalid_argument]. *)

(** The named fields of a datatype: for each constructor in declared order,
    the name of each argument or [None] where it is unnamed, and the
    selector and the update of each named field, ordered by name. A named
    field occurs once in every constructor, with one type; the package that
    declares the selectors checks that. Built only by {!fields}. *)
type fields = private {
  names : Ident.t option list list;
  selectors : (Ident.t * term) list;  (** [x : T → τ], one for each named field. *)
  updates : (Ident.t * term) list;
      (** [with_x : τ → T → T], one for each named field, under the
          update's own name. *)
}

val fields : names:Ident.t option list list -> selectors:(Ident.t * term) list -> updates:(Ident.t * term) list -> fields
(** Field metadata, checked for one selector and one update for each named
    field and constants throughout; a breach is a bug in the caller,
    reported with [Invalid_argument]. *)

(** The immediate-subterm relation of a recursive datatype, as
    {!Subterm} defines and documents it: the relation, its equations, one
    for each constructor in declared order, and its well-foundedness. *)
type subterm = {
  relation : term;
  equations : thm list;
  well_founded : thm;
}

type state
(** Immutable metadata for a signature. *)

val empty : state

val datatypes : state -> (Ident.t * t) list

val datatype : state -> Ident.t -> t
(** The datatype of the given name; refused when there is none. *)

val datatype_opt : state -> Ident.t -> t option
(** The datatype of the given name, if it is one. *)

val datatype_of_constructor : state -> Ident.t -> t
(** The datatype a constructor, named by the argument, belongs to; refused
    when the name is not a constructor's. *)

val datatype_of_constructor_opt : state -> Ident.t -> t option
(** The datatype a constructor belongs to, if the name is a constructor's. *)

val declared_at : state -> simple_type -> t option
(** The registered datatype whose type constructor is the head of the given
    type, uninstantiated, if there is one. *)

val is_constructor : state -> string -> bool

val register : state -> Ident.t -> t -> state

val field_names : state -> Ident.t -> fields option
(** The named fields of a datatype, if it has any. *)

val register_fields : state -> Ident.t -> fields -> state
(** Record the named fields of a registered datatype, once, with one name
    for each argument of each of its constructors. *)

val record_subterm : state -> Ident.t -> subterm -> state
(** Record the subterm relation of the registered datatype of that name,
    by which a recursive definition over it can terminate. Fails if the
    datatype is not registered or its relation is already recorded. *)

val subterm : state -> Ident.t -> subterm option
(** The recorded subterm relation of a datatype, if any. *)

val merge : state list -> state
(** Join metadata from imports without redeclaring any kernel symbol. *)

val is_field : arg -> bool
(** Whether a constructor argument is a plain field. *)
