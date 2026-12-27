(** Checked conditional inhabitance, without assumptions about concrete types.

    Every theorem here has the shape [⊢ (∃x : σ₁. ⊤) ⇒ … ⇒ (∃x : σₙ. ⊤) ⇒ ∃x : τ. ⊤]:
    one premise for each type parameter the witness needs, in declared
    order, and then one for each field type no search could inhabit. *)

val proposition : Kernel.simple_type -> Kernel.term
(** [proposition ty] is [∃x : ty. ⊤]. *)

val prove : ?constructors:Kernel.term list -> ?chosen:Kernel.term -> ?sorts:Kernel.simple_type list ->
  Syntax_context.t -> parameters:Kernel.simple_type list -> Kernel.simple_type -> Kernel.thm
(** Construct a witness from parameters, constructors and defined
    constants, applying functions to constructed arguments and resolving
    class dictionaries through their visible instances. The candidates are
    the type's own [constructors], then those of each registered datatype
    heading the type, a type within it or a field of one of those
    constructors, and so on, in the order first met, and then the
    constants defined in the namespace of one of those type constructors,
    in the order of their names: what the declaration depends on, so that
    the theorem does not change with the other theories imported beside
    them, nor with the names they declare. Candidates whose support is
    intuitionistic are tried alone first, so that the theorem is at grade
    [I] wherever a value of that grade can be found.
    Function application search is bounded and tries shallow witnesses
    first; a constructor recursive at larger arguments, as
    [Cons : α → seq (α × α) → seq α] is, is not followed into ever larger
    types. The result assumes inhabitance only of [parameters]; it never
    assumes a concrete type inhabited.

    When the search finds no value, the type is inhabited on condition
    that the fields of the constructor [chosen] are, as {!constructed}
    gives it: a premise for each field type no search inhabits. [chosen]
    defaults to the {!chosen} constructor of the registered datatype
    heading the type, at the type. Without one, the first of
    [constructors] whose fields mentioning one of [sorts], the types of
    the declaration's group, the search fills, as it fills a nested
    argument with an empty container, gives it on condition of its other
    fields alone. A theorem the search proves is never replaced by a
    conditional one. Otherwise a failed search supplies no certificate,
    changes no context and is refused. *)

val constructed : Syntax_context.t -> parameters:Kernel.simple_type list -> Kernel.term -> Kernel.simple_type -> Kernel.thm
(** [constructed syntax ~parameters constructor ty] is the inhabitance of
    [ty] built by [constructor] from its fields. Each field is searched for
    as {!prove} searches, on its own; a field type the search cannot inhabit
    becomes a premise beside the parameters', one for each such type, in
    the order the fields first need them. A record is as inhabited as its
    fields, and may be empty, so its inhabitance is this for its
    constructor; any other type falls back on it through {!prove}. *)

val chosen : sorts:Kernel.simple_type list -> Datatype_registry.constructor list -> Kernel.term option
(** The constructor through which a datatype is inhabited when no closed
    value is found: the first, in declared order, none of whose arguments
    holds a value of the datatype. [sorts] are the types of the datatype's
    group, its own alone outside a mutual group. An argument holds such a
    value when it is recursive, nested in a container, or a field whose
    type mentions the type constructor of one of [sorts], as a sibling of
    the group seen as a field does. A datatype every constructor of which
    is recursive or nested has no chosen constructor: its inhabitance is
    the search's, or that of a constructor whose arguments of the group
    the search fills ({!prove}). *)
