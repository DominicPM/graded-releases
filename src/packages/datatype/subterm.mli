(** The immediate-subterm relation of a recursive datatype and its
    well-foundedness: the evidence by which a recursive definition over the
    datatype terminates.

    For a datatype [T] with a constructor taking a recursive or nested
    argument, [T.subterm y x] holds when [y] is one of the recursive
    arguments of the constructor [x] is built by, or is stored in one of its
    nested arguments: [T.subterm l (Cons a l)], [T.subterm t1 (Node t1 a
    t2)] and [T.subterm t2 (Node t1 a t2)], and [T.subterm t (Node x ts)]
    for each member [t] of [ts : list (rose α)]. It is defined through the
    datatype's eliminator, as the case analysis of [x] whose branch for each
    constructor is the disjunction of the equations [y = t] over its
    recursive arguments [t] and of the public memberships [member y u] of
    its nested arguments [u], in declared order, or [⊥] when it has none, so
    nothing beyond one definition enters the signature. Its equations
    [T.subterm.simps] state that case analysis constructor by constructor,
    and [T.subterm_well_founded] proves [well_founded T.subterm] by
    structural induction, at the grade of the datatype's induction theorem.
    The transitive closure of the relation, [Prelude.Termination], relates
    a value to every value inside it at any depth. *)

open Kernel

type t = Datatype_registry.subterm = private {
  relation : term;
      (** [T.subterm : T → T → prop], at the datatype's declared type. *)
  equations : thm list;
      (** [⊢ ∀y args. T.subterm y (c args) = (y = t1 ∨ … ∨ member y u ∨ …)],
          with [⊥] for a constructor without recursive or nested arguments,
          one for each constructor in declared order. *)
  well_founded : thm;
      (** [⊢ well_founded T.subterm]. *)
}

val membership : simple_type -> Datatype_registry.nesting -> term -> term -> term
(** [membership ty nesting y u]: the nested argument's public membership
    [member y u] at the datatype [ty], beta-normal, as the equations of
    [T.subterm] state it. *)

val projections : thm list -> thm list -> thm list
(** [projections paths guards]: for each guard [Γ ⊢ v = c xs] that takes
    a value apart at a constructor one of the path rules [paths] of a
    nesting ({!Datatype_registry.nesting}) projects, [Γ ⊢ x = π v] for each field [x] the rule reads, as [t =
    fst p] from [p = (t, n)]: the field as the public membership, written
    by access paths, reaches it. A value itself so reached, outermost
    guards first, is read by its own path, as [r = fst (snd p)] from [p =
    (n, q)] and [q = (r, k)]. Each other guard that mentions a field so
    read is also given restated at the paths, as [Γ ⊢ member y (fst p)]
    from [member y t] and [t = fst p]. *)

val member_holds :
  simple_type -> Datatype_registry.nesting -> term -> term -> term -> member:thm -> every:thm -> thm
(** [member_holds ty nesting p y u ~member ~every] proves [Γ ⊢ p y], the
    application unreduced, from [member : Γ ⊢ member y u] and
    [every : Γ ⊢ every p u], each up to beta and eta, through the laws
    identifying the public membership and universal predicate with the
    container's. *)

val name : Ident.t -> Ident.t
(** [name T] is [T.subterm]. *)

val well_founded_name : Ident.t -> Ident.t
(** [well_founded_name T] is [T.subterm_well_founded]. *)

val define :
  Environment.t -> fact:(string -> thm option) -> datatype:Ident.t -> Datatype.t -> t option
(** [define environment ~fact ~datatype entry] defines [T.subterm] for the
    datatype [entry], named [datatype], proves its equations and its
    well-foundedness, and records them in the environment's datatype
    registry, where a recursive definition looking for its termination
    order finds them. It is [None], and declares nothing, when no
    constructor takes a recursive or nested argument, when the datatype has no
    eliminator, or when [fact] does not resolve
    [Prelude.WellFounded.well_founded_intro], as within the prelude theories
    that precede it. Fails if [T.subterm] is already declared; a failure
    leaves the builder as it was. *)

val abstraction : Environment.t -> fact:(string -> thm option) -> Datatype.t -> t option
(** The same relation as {!define}'s, declaring nothing: the closed
    abstraction [λy x. T.case … x] itself, with its equations and
    well-foundedness stated of it, for a datatype whose relation is not
    recorded, as the numbers are, being primitive and registered before
    [Prelude.WellFounded]. [None] under the same conditions as {!define}. *)

val find : Environment.t -> fact:(string -> thm option) -> simple_type -> t option
(** The subterm relation of the registered datatype whose type has the head
    of the given one, at its declared type: the recorded one, or else its
    {!abstraction}. [None] for a type that is not a recursive datatype. *)

val documentation : datatype:Ident.t -> t -> string
(** The Markdown documentation of [T.subterm]: what it relates, and its
    equations as [T.subterm.simps] states them. *)
