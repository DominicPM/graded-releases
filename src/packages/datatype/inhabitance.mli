(** Checked conditional inhabitance, without assumptions about concrete types.

    Every theorem here has the shape [⊢ (∃x : σ₁. ⊤) ⇒ … ⇒ (∃x : σₙ. ⊤) ⇒ ∃x : τ. ⊤]:
    one premise for each type parameter the witness needs, in declared
    order, and then one for each field type no search could inhabit. *)

val proposition : Kernel.simple_type -> Kernel.term
(** [proposition ty] is [∃x : ty. ⊤]. *)

val prove : ?constructors:Kernel.term list -> ?chosen:Kernel.term -> Syntax_context.t ->
  parameters:Kernel.simple_type list -> Kernel.simple_type -> Kernel.thm
(** Construct a witness from parameters, registered constructors and defined
    constants, applying available functions to constructed arguments and resolving
    class dictionaries through their visible instances. The type's own
    [constructors] are tried first by themselves, and only a search they
    cannot complete without a parameter gathers the signature's constructors
    and constants, each tried only for a type its result can take, so the
    theorem is the one the whole search gives. Function application
    search is bounded and tries shallow witnesses first. The result assumes
    inhabitance only of [parameters]; it never assumes a concrete type inhabited.

    When the search finds no value, the type is inhabited on condition
    that the fields of the constructor [chosen] are, as {!constructed}
    gives it: a premise for each field type no search inhabits. [chosen]
    defaults to the {!chosen} constructor of the registered datatype
    heading the type, at the type. A theorem the search proves is never
    replaced by a conditional one. Without a chosen constructor a failed
    search supplies no certificate, changes no context and is refused. *)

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
    is recursive has no chosen constructor: its inhabitance is the search's
    alone. *)
