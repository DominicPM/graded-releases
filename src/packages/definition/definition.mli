(** Conservative function definitions from typed presentations. *)

val define : Environment.t -> ?simp:bool -> ?oracle:bool -> Definition_spec.t -> Kernel.thm
(** Declare a constant and return its universally quantified equations.
    A plain definition has one clause with variable arguments. Equations
    with constructor patterns are a definition by pattern matching, as
    {!define_function} reads them, and return its completed equations.

    The package checks presentations supplied directly as OCaml values,
    refusing a malformed one with {!Refusal.Refused}: no equation, more than
    one equation without patterns, or a recursive call without a constructor
    pattern to recurse on. Declarations are transactional; failed
    definitions leave the signature unchanged.

    A nonempty class context registers the leading dictionary arguments for
    subsequent parsing, printing and simplification, including for direct
    OCaml callers.

    Successful equations become the theory's simplifier rules unless
    [~simp:false] is passed. Source theories choose between the two by the
    keyword they write: a [fun] matches on a constructor, so its equations
    compute and are registered, while a [def] is a simple equation whose
    unfolding is left to whoever needs it. A caller assembling a presentation
    directly makes the same choice for itself; the selectors, updates and
    method projections built by the structure and class packages are definitions
    in this sense, and pass [~simp:false] while registering
    abstraction-preserving laws of their own.

    With [~oracle:true] a plain definition is an untrusted oracle
    ({!Code_registry.entry}): its equations give a reference value, and an
    export may replace it by any code of its type. A definition by pattern
    matching cannot be one, and is refused.
    Use {!Parser.parse_definition} for concrete syntax. *)

type function_ = {
  equations : Kernel.thm;
  induction : Kernel.thm;
  cases : Kernel.thm;
  case_names : string list;
}
(** A function by pattern matching: its completed equations, its functional
    induction rule [∀P. (case₁ ∧ … ∧ caseₙ) ⇒ ∀x₁ … xₖ. P x₁ … xₖ], with one
    case per completed equation and an induction hypothesis for each of its
    recursive calls under the guards that reach it, and its case rule
    [∀x₁ … xₖ thesis. (∀vs. xᵢ = pᵢ ⇒ thesis) ⇒ … ⇒ thesis]. The rules range
    over the explicit arguments; the fixed leading ones stay free.
    [case_names] names the cases of both rules alike. *)

exception Not_structural of { name : string; calls : (int * Kernel.term) list; unfolding_limit : bool }
(** Raised by {!define}, {!define_function} and {!define_match_function}
    when a recursive definition is not structurally recursive: no argument
    is one on which every recursive call descends to an immediate recursive
    subterm. [name] is the function's qualified name. [calls] is nonempty and
    lists the calls that fail to descend on the argument the case tree
    splits first, each with the number of its equation, counting from one,
    in the order the case tree reaches them. A call is the function's base
    name, as a variable, applied to the call's arguments. The signature is
    unchanged, as after any failed definition. [unfolding_limit] says
    that a map over a nested argument, written through definitions, was
    read with one of them left folded, the definitions it is written
    through being unfolded only to {!maximum_unfoldings}. A front end may
    justify the definition by well-founded recursion instead, or report
    {!not_structural_message}. *)

val maximum_unfoldings : int
(** How many definitions, nearest first, a map over a nested argument is
    unfolded through to read it as that argument's public map. *)

val not_structural_message : ?matrix:string -> Environment.t -> calls:(int * Kernel.term) list -> unfolding_limit:bool -> string
(** The rejection of a definition that is not structurally recursive, quoting
    the first of [calls] and asking for a [termination] clause. With
    [matrix], the call matrix a search for an order along the arguments'
    subterms set out, the rejection says that no such order was found and
    sets it out too. With [unfolding_limit], it adds that only the first
    {!maximum_unfoldings} definitions a map is written through were
    unfolded. Raises [Invalid_argument] when [calls] is empty. *)

val define_function : Environment.t -> ?definitions:(string -> Kernel.thm list) -> ?fixed:int -> Definition_spec.t -> function_
(** Define a function by structural recursion from pattern equations. The
    equations are read in order, the first that matches an argument vector
    giving its value, and are compiled by {!Pattern_match.compile} into case
    analyses. They must cover every argument vector, and every equation must
    be reachable. Recursive calls must be fully applied and descend to an
    immediate recursive subterm of one argument, the same in every call,
    which the compiled tree splits first; the other arguments may change.
    A value stored in a nested argument of that split is an immediate
    subterm when the call reaches it on an access path of the argument, as
    [f (u e)] or [f (fst u)], or within the argument's public map of a
    function whose argument occurs only as the argument of calls, as
    [List.map f ts] or [List.map (λt. g (f t)) ts]; the recursion's image of
    the argument then expresses the call, and the completed equations are
    recovered from it by the map's composition and path laws. A map whose
    function takes its elements apart by a tuple pattern, [λ(t, n). (f t,
    n)], reads by the projections of the argument's access paths; one
    written through definitions, such as [map_items f ts] for a [def]
    standing for [List.map (Product.map f identity) ts], reads through
    their unfoldings, [definitions (c ^ ".def")] for each constant [c] it
    reaches that is not the public map's own.
    The leading [fixed] arguments after the class dictionaries are fixed
    parameters, such as those of a locale. Class dictionary arguments are
    registered; the equations are not registered. *)

val validate : ?siblings:Kernel.term list -> Environment.t -> Definition_spec.t -> unit
(** Check nominal signature membership, dictionary contexts, equation arities,
    that patterns apply constructors fully and are linear, variable scopes, and
    result types without declaring anything. Recursion packages share this
    boundary. A right side may also apply the variables [siblings], the
    functions defined together with this one. A breach is refused with
    {!Refusal.Refused}. *)

val validate_group : Definition_spec.t list -> unit
(** Check that functions defined together have distinct names, before any is
    analysed, refusing a repeated one with {!Refusal.Refused}. *)

exception Not_structural_group of string
(** Functions defined together that are not structurally recursive over a
    group of datatypes declared together, with the reason, as a rejection
    words it: one has no constructor pattern, their types are not one
    group's, or a call is not on an immediate subterm. *)

type group = {
  functions : function_ list;  (** Each function's own, in the order of the presentations. *)
  induction : Kernel.thm;
      (** The joint induction rule, [∀P₁ … Pₘ. (cases) ⇒ (∀x̄₁. P₁ x̄₁) ∧ … ∧ (∀x̄ₘ. Pₘ x̄ₘ)],
          with a case for each completed equation of each function, in
          order, and an induction hypothesis at the predicate of the
          function called for each call of any of them. *)
  case_names : string list;  (** The joint rule's cases, each function's [eqN] after its name. *)
}
(** Functions defined together. *)

val define_mutual_functions : Environment.t -> Definition_spec.t list -> group
(** Define functions together by structural recursion over the types of a
    group declared together, one function on each type of the group, from
    pattern equations, each read as {!define_function} reads its own. Each
    function's tree splits first the argument its first equation matches,
    and every call of any of the functions, in any of their equations,
    descends to an immediate subterm of that split of the type the called
    function recurses on. The functions are given by the group's joint
    recursion and each is specified in turn, with the earlier ones in
    place, so its equations may call all of them. The functions take no
    class context, share their type variables and recurse on the group at
    the same parameters. Each has its own completed equations, case rule
    and induction rule, in which the calls of the other functions are
    terms like any other, and they have a joint induction rule, by the
    group's joint induction. Raises {!Not_structural_group} when the
    functions do not recurse structurally over a group, declaring
    nothing. *)

val patterned : Definition_spec.t -> bool
(** Whether some equation matches a constructor. *)

val define_match_function : Environment.t -> ?definitions:(string -> Kernel.thm list) -> ?fixed:int -> Match_spec.t -> function_
(** Define a total function using rich sequential patterns, including Boolean
    guards. Completed equations and functional/case rules carry their path
    conditions; structural recursive calls in guards and bodies must descend,
    read as {!define_function} reads them.
    Class dictionary arguments are registered; the equations are not. *)
