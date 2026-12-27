(** Datatypes, derived by conservative
    extension.

    A datatype is declared from a {!Datatype_spec.t} value, a group of one
    sort. Constructor arguments are existing field types, explicit
    recursive positions, or nested arguments storing the datatype inside a
    certified container, as [list (rose α)] does. Type parameters may be
    phantom, including at empty parameter types. Several datatypes may be
    declared together as a group of sorts whose constructors refer to one
    another. A datatype declared alone may be nonuniform, recurring at
    other instances of one parameter, as [seq (α × α)] does in
    [data seq α = Nil | Cons α (seq (α × α))]; {!Nonuniform} constructs it.
    {!Parser.parse_datatype} provides the concrete syntax front end.

    Nothing is added to the kernel.  A value is represented by the labelled
    paths of its tree: for each constructor, a relation between paths and
    the tuples of that constructor's other arguments.  A nested argument
    contributes its container's shape to the tuple and reaches each value it
    stores through a step naming its position.  Raw constructors on
    these representations are term definitions, the datatype is the
    comprehension type of the least set of representations closed under
    them, an inductive definition, and the constructors are introduced by
    unique specification.  The constructors' distinctness and injectivity,
    structural induction, cases, and the recursion theorem are then derived,
    all at the joined support of the field types (grade [I] for constructive fields).

    An enumeration, a datatype without parameters whose constructors take
    no arguments, is instead the comprehension of the numbers below its
    number of constructors, constructor [i] standing for [i], and its
    recursion theorem comes from that of the numbers. It has the same
    theorems, under the same names and at the same grade, with no step
    that compares two constructors except distinctness.

    A record, a datatype of one constructor whose arguments are all
    fields, is instead the comprehension of the tuple of its fields under
    [⊤], its constructor the unique function onto the element representing
    each tuple. Its cases, induction and recursion come from the
    projections of the representation, without trees or a recursion
    graph, and are stated exactly as those of any other datatype. *)

(** Declarations are transactional: failure restores the kernel signature.
    The records below are private so their metadata and theorems cannot be
    assembled inconsistently by callers. *)

open Kernel

(** {1 Datatypes} *)

(** An argument of a constructor: an existing type, the datatype itself,
    or the datatype stored inside a certified container. *)
type arg = Datatype_registry.arg = Field of simple_type | Rec | Nested of Datatype_registry.nesting

(** The type of an argument of a constructor of the given datatype type. *)
val argument_type : simple_type -> arg -> simple_type

(** A declared constructor, with its canonical name and typed fields. *)
type constructor = Datatype_registry.constructor = private {
  name : Ident.t;
  constant : term;
  arguments : arg list;
}

(** A datatype and its theorems, as the registry records it. *)
type t = Datatype_registry.t = private {
  ty : simple_type;  (** The type, applied to its parameters. *)
  constructors : constructor list;
      (** Each constructor's name, constant, and arguments in declared order. *)
  shape : Datatype_registry.shape;
      (** [⊢ ∀args args'. (c args = c' args') = ⊥] for each ordered pair of
          distinct constructors, read with {!distinct}.

          There are quadratically many, deliberately. The simplifier
          rewrites with the equations it is given and nothing else, so
          every ordered pair needs its own rule for [simp] to close
          [c args = c' args'] at once, as a citation of [T.distinct]
          expects. A linear presentation would weaken that: one through a
          constructor index, [index (c args) = i], leaves the goal [i = j]
          between numerals for arithmetic to settle, and one through
          neighbours, [c_i args ≠ c_(i+1) args'], does not rewrite a pair
          that is not adjacent at all. Only half the pairs are derived from
          the representation; each converse follows by symmetry.

          An enumeration's [k (k − 1)] rules are not proved when it is
          declared. Its [T.distinct] is a simplification procedure instead,
          which proves the rule an equation of two constructors needs from
          their indices when the equation arises, and which a proof cites by
          that name in a simplifier section; the list is proved the first
          time a reader asks for it.

          An enumeration, a datatype without parameters whose constructors
          take no arguments, also has an index {!Datatype_registry.as_enumeration}:
          [T.index : T → ℕ], the representation numbering the constructors
          from zero in declared order, with its values [T.index.simps],
          [⊢ T.index c_i = i], which are simplification rules, and
          [T.index_injective], [⊢ ∀x y. (T.index x = T.index y) = (x = y)].
          Equality of an enumeration is thereby equality of numbers: an
          instance of decidable equality tests [T.index x == T.index y], and
          its law follows from [T.index_injective] without comparing two
          constructors. *)
  injective : thm list;
      (** [⊢ ∀args args'. (c args = c args') = (x1 = x1' ∧ ... ∧ t1 = t1' ∧ ... ∧ u1 = u1' ∧ ...)]
          for each constructor with arguments: fields, then recursive
          arguments, then nested arguments. *)
  induct : thm;
      (** [⊢ ∀p. (∧_c ∀args. h1 ∧ ... ∧ hn ⇒ p (c args)) ⇒ ∀d. p d], with a
          hypothesis [p t] for each recursive argument [t] and [every p u],
          the public universal predicate of its container, for each nested
          argument [u], in declared order. *)
  cases : thm;  (** [⊢ ∀d. ∨_c ∃args. d = c args]. *)
  recursion : thm;
      (** [⊢ ∀f1 ... fk. ∃!fn. ∧_c ∀args. fn (c args) = f_c args r1 ... rn],
          with a result [fn t] for each recursive argument [t] and [map fn
          u], the public map of its container, beta-reduced, for each nested
          argument [u], in declared order. *)
  result_ty : simple_type;  (** The result type variable of {!field-recursion}. *)
  eliminator : Datatype_registry.eliminator;
      (** The eliminator [T.case : (σ1 → α) → ... → (σk → α) → T → α], with
          one function for each constructor, of all its arguments, in
          declared order, and its equations
          [⊢ ∀f1 ... fk args. T.case f1 ... fk (c_i args) = f_i args]. It is
          defined from {!field-recursion} by unique specification, and the
          declaration also gives it the case-analysis notation
          [T.case_analysis] and makes its equations simplification rules.
          Every datatype this package declares has one. *)
  group : Datatype_registry.group option;
      (** For a sort of a group declared together, the group's sorts and
          its joint induction and recursion. *)
}

(** The datatypes declared so far, in canonical name order. *)
val datatypes : Environment.t -> (Ident.t * t) list

(** The declared datatype whose type constructor heads the given type,
    instantiated at it, if there is one. Found through the registry, so
    linear in neither the declarations nor the rules of the datatype. *)
val at_type : Datatype_registry.state -> simple_type -> t option

(** The datatype of the given name; refused when there is none. *)
val datatype : Environment.t -> Ident.t -> t

(** The datatype of the given name, if it is one. *)
val datatype_opt : Environment.t -> Ident.t -> t option

(** The datatype that a constructor, named by the argument, belongs to. *)
val datatype_of_constructor : Environment.t -> Ident.t -> t

(** Instantiate a datatype's parameters, including all constructor and theorem
    metadata. Substitutions for other type variables are ignored. The recursion
    result variable remains independent, renamed to avoid actual parameters. *)
val instantiate : (simple_type * type_variable) list -> t -> t

(** The datatype's distinctness rules, {!field-distinct}, proving an
    enumeration's on this first request for them. *)
val distinct : t -> thm list

(** The eliminator constant of a datatype, at its declared type. *)
val eliminator : t -> term

(** Conditional inhabitance, with premises for the type parameters. A
    record, being the comprehension of its fields' tuple, has a further
    premise for each field type with no value built from the parameters.
    Any other datatype has the search's theorem, {!Inhabitance.prove}, or,
    when the search finds no value, the record's for its
    {!Inhabitance.chosen} constructor: the first holding no value of the
    datatype's group; without one, the record's for the first constructor
    whose fields of the group the search fills. *)
val inhabited : Environment.t -> t -> thm

(** For an enumeration with constructors [C_1 … C_k], the expansions of
    its quantifiers into its constructors, published as [T.forall] and
    [T.exists]: [⊢ ∀p. (∀x. p x) ⇔ p C_1 ∧ … ∧ p C_k] and
    [⊢ ∀p. (∃x. p x) ⇔ p C_1 ∨ … ∨ p C_k], right-nested, both at grade
    [I] and derived from {!field-cases} without deciding any equality.
    [None] for a datatype that is no enumeration, whose values need not
    be finitely many. *)
val quantifier_expansions : t -> (thm * thm) option

(** {1 Proof} *)

(** Reduce a goal [∀d. p d], for [d] of the datatype, to the premises of
    its structural induction theorem. *)
val induction_tactic : t -> Tactics.tactic


(** The resolution of nested arguments to certified containers, which the
    container package supplies above this one. *)
module type Nesting = sig
  val resolve : ?providers:(string -> Theory_name.t list) -> Environment.t -> name:Ident.t -> hole:simple_type ->
    sort:int -> simple_type -> Datatype_registry.nesting
  (** [resolve ?providers environment ~name ~hole ~sort body] certifies
      [body], in which the type variable [hole] stands for sort [sort] of
      the group, as a container in [hole], with its map, public map,
      universal predicate and membership and their checked laws.
      Declarations go under [name]'s internal namespace; failure rolls
      back. [providers], given the qualified name of a type constructor,
      names the theories, not imported here, that register a container
      interface for it, so that a refusal can name the import it needs;
      none by default. *)
end

(** A group of datatypes declared together: its sorts in declared order,
    their joint induction
    [∀p₁ … pₘ. steps ⇒ (∀d. p₁ d) ∧ … ∧ (∀d. pₘ d)], with one step for each
    constructor of each sort, in order, whose hypotheses hold of its
    recursive arguments, each at the property of its own sort, and their
    joint recursion
    [∀f₁ … fₖ. (∃fn₁ … fnₘ. E[fn̄]) ∧ (∀g₁ … gₘ g'₁ … g'ₘ. E[ḡ] ∧ E[ḡ'] ⇒ g₁ = g'₁ ∧ … ∧ gₘ = g'ₘ)],
    with a function [fnₛ : Tₛ → βₛ] for each sort [s], into a result type
    variable of its own, and the equation
    [∀args. fnₛ (c args) = f_c args (fn_{s₁} t₁) … (fn_{sₙ} tₙ)] in [E] for
    each constructor [c] of each sort, in order, at its recursive arguments
    [t₁ … tₙ] of sorts [s₁ … sₙ].  The functions have results of different
    types, so their existence and uniqueness are stated apart rather than
    as the unique existence of one tuple.  For a group of one sort the two
    principles are that sort's induction and recursion. *)
type group = { datatypes : t list; inhabited : thm list; mutual_induct : thm; mutual_recursion : thm }
(** [inhabited] gives each sort's {!inhabited}, in the order of [datatypes]:
    for a sort other than a record, the theorem of the value its declaration
    found to accept it, so that no search runs again to publish it. *)

val distinctness_procedure : Environment.t -> Ident.t -> Simp.simpset -> Conversion.conversion
(** The distinctness procedure [T.distinct] of the datatype registered under
    the name, an enumeration or one indexed by its eliminator, as its
    declaration added it: [(C_i xs = C_j ys) = ⊥] for constructions by two
    distinct constructors, at any instance of the type, and nothing for any
    other term. *)

val with_distinctness : Simp.simpset -> Constructor_distinctness.t -> Simp.simpset
(** The simpset with the distinctness procedure [T.distinct] of the
    datatype of this basis, as {!Datatype_registry.distinctness} gives it,
    tried only on equations of the type: each rule an equation needs is
    proved from the basis in the kernel, and no other. *)

(** A datatype package specialised to explicitly constructed representation
    theories. The metadata type is shared between all package instances. *)
module type Package = sig
  val define_group : Environment.t -> ?nesting:(module Nesting) -> ?fields:Ident.t option list list -> Datatype_spec.t -> group
  (** Declare a group of datatypes over one representation.  [fields] names
      the fields of the constructors, one list for each constructor of each
      sort in declared order; the variables the cases and induction
      theorems of a record, a type of one constructor, bind for a named
      field take its name.  Each sort has
      its own constructors, distinctness, injectivity, cases, recursion and
      eliminator; its own induction and recursion treat the arguments of
      its siblings as fields, and the joint induction reaches every sort.
      Every sort must have a finite constructor-generated value: a direct
      recursive argument is counted before anything is declared, and a
      nested one, whose container may or may not hold a value without
      one of the sort, by the search for an inhabitant.  A nested
      argument is resolved with [nesting]; without it a nested argument is
      refused, as it is in a group of more than one sort. *)

  val define_types : Environment.t -> ?nesting:(module Nesting) -> ?fields:Ident.t option list list -> Datatype_spec.t -> t list
  (** The sorts of {!define_group}, in declared order. *)
end

module Make (_ : Environment.S) (_ : Nat_representation.S) (_ : Unit_representation.S) (_ : Tuple.S) : Package

(** A package that resolves nested arguments with the given resolution
    unless a declaration supplies another. The containers that certify
    nested arguments are themselves built with the base package, so the
    resolution sits above it rather than inside it. *)
module With_nesting (_ : Package) (_ : Nesting) : Package
