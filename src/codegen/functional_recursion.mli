(** Checked finite execution of selected recursive implementations.
    These receipts concern the explicit source call model, not native bytes. *)
type t

type helper = {code : Functional_ir.t; equations : Graded.Kernel.thm list}
(** An explicitly selected current helper implementation, with its actual
    source correspondence and equations. Neither this input nor its expansion
    grants execution authority. *)

type helper_index
val empty_helper_index : helper_index
val index_helpers : control:Graded.Search_control.t -> helper list -> helper_index
(** Build one invocation-owned nominal inventory for an export or validation.
    Only helpers actually consulted by callback analysis consume its selection
    allowance; their exact current equations are admitted during reconstruction.
    Unused bodies and proofs are not traversed or retained by receipts. *)

val certify : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?context:Graded.Theory.t -> ?syntax:Graded.Syntax_context.t -> ?contexts:Graded.Theory.t list ->
  ?helpers:helper_index -> equations:Graded.Kernel.thm list ->
  Graded.Theory.t -> Functional_ir.t -> (t, Problem.t list) result
(** Reconstruct the actual selected IR as a finite-call computation body, then
    prove finite evaluation by the input datatype's checked induction theorem.
    The structural input is the first datatype parameter, in any position,
    that every actual saturated self call replaces by a recursive constructor
    field, either directly or through one further match on such a field. The
    two-level case uses a strengthened induction property that also proves
    execution for the input's immediate children. Within a further match on
    such a field, the constructor applied to that match's fields counts as the
    field, as an as-pattern binds it. Other parameters, of any type, either
    pass unchanged through every self call, and the source model closes over
    them, or are accumulators that some call changes, which the model pairs
    with the input as each step's state. A directly let-bound self call may
    supply the accumulator of a later structural call: the model's checked
    actual-result bind sequences the continuation at precisely that result.
    So may a self call written in an accumulator of another, as [f y s] is
    in [f x (f y s)]: the bind runs the innermost such call first, found
    through applications and operations alone, and the continuation is the
    same expression with that call's actual result in its place.
    A custom independent-call model without this capability refuses such a
    selection. A tuple pattern [let (a, b) = v in t], the local definition
    [c v (uncurry (λa b. t))], is in the IR the definition of a fresh value
    and a case on it by its datatype's eliminator, a nested pattern casing
    on its last field in turn ({!Functional_ir.lower}), which the step keeps
    as a local definition and a case; a pattern of a self call's result is
    sequenced by the bind as a directly bound call is. So is a case on a
    self call's result: the continuation cases on the actual result, and
    its branches may call again with that result's fields in their state. The result is
    first-order. A reached branch
    may contain any finite nonempty batch of independent calls. Ordered result
    lists have exactly the requested arity. The continuation returns the
    actual first result on other list shapes, which evaluation cannot supply.
    A case on anything but the input, such as a Boolean test choosing between
    calls, is taken apart by its datatype's split rule. The induction runs over a step
    function known only by its value at each constructor of the input, which
    the actual body then satisfies by reflexivity, so an induction hypothesis
    at a field's state applies before the body's cases on accumulators reduce.
    Pass-through parameters, the step and its defining equations are fixed
    before structural induction, while changing accumulators remain
    quantified in each induction hypothesis, which so states the exact result
    at a smaller input outright. Each induction case is proved one branch
    of the step at a time: the equivalence between the step's evaluation and
    the source's value is split whole on the step's first test, and each case
    is then proved apart under its path condition, so that a step costs one
    obligation per branch rather than doubling at each test. Every test of
    the step's own computation is taken apart, however deeply nested the
    patterns that bound its variable, except a test of a value of the
    input's type, which the induction accounts for. A curried step's
    returned function is compared with the source's pointwise, at fresh
    trailing arguments that its tests may take apart.
    Helper calls, selected source operations such as the natural successor,
    local callable invocations and source lambdas without self calls are pure
    source terms of the computation. This receipt does not account for their
    execution: each such global needs its own earlier operational account, and
    each operation its validated selection, which
    [Functional_program.validate_execution] requires, so a helper in the same
    call cycle remains unadmitted. Explicitly selected [helpers] may expose
    nonrecursive callback consumers through bounded hygienic expansion. Their
    current equations and source correspondences are independently admitted,
    and the complete execution proof still binds the original caller. The
    receipt retains exactly those helper identities and selections used, for
    revalidation. A self call inside a source lambda that passes the
    lambda's binder only after the input, as [allb (λ(x, y). f fuel x y)
    pairs] does, is accounted for curried: each step takes the leading
    parameters and the input, returns the function of the parameters after
    the input, and calls the function at the call's leading arguments and
    input alone, applying the result to the rest. A function mapped over a
    nested argument, as [map (f fixed) children] or its eta-expansion, takes
    its input from the map and is curried the same way when parameters follow
    the input. Any other self call inside a source lambda that depends on its
    binder escapes the computation and is refused, as are result-dependent
    structural inputs,
    recursive calls in embedded cases that cannot be exposed through a pure
    application context, and calls of other functions
    in the same call cycle, which {!certify_group} admits. Top-level
    cases, including cases exposed inside applications or selected operations,
    retain branch-specific computations. Exposing a case never crosses a
    lambda, local definition or codata boundary; the complete execution and
    correspondence proofs still bind the original source body. Schematic datatype copies are
    admitted by the same checked induction; no global equality dictionary is
    required.
    Source cases need their declared checked case combinators; constructor
    combinators used to materialize cases are not treated as arbitrary helpers.
    Exactly one recursion model package ([native_mapping] with a [recursion]
    clause) must be visible from the retained declaring [context], or else from
    the checked theory: none or several give [export.recursion.model]. Its
    computation type, constructors, call list, relation and laws are the only
    model the proofs use, and the package and every contextual theorem are
    independently admitted in the supplied current signature and world.
    Selected equations, coverage, actual instances and all proofs are checked
    independently of any declaration recursion hint or original termination.
    A unary nonstructural call may use the source function's checked induction
    theorem as a candidate proof rule. Its predicate ranges over the explicit
    parameters in declared order, those passed unchanged among them, and a
    case that the reasoner does not prove whole is proved one branch at a
    time, as an induction case is. Canonical instance equations normalize
    that rule, and the complete finite-execution statement for the actually
    selected equations is still proved and validated. The original theorem
    alone does not admit another implementation; unchanged calls are refused. *)

val validate : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?context:Graded.Theory.t -> ?syntax:Graded.Syntax_context.t -> ?contexts:Graded.Theory.t list ->
  ?helpers:helper_index -> equations:Graded.Kernel.thm list ->
  Graded.Theory.t -> Functional_ir.t -> t -> (t, Problem.t list) result
(** Before consumption, reconstruct the body's binding to the supplied current
    IR and equation selection, and check the actual closed execution proofs in
    this signature and world. A receipt cannot authorize another selection,
    type instance, source body or signature, or evidence exceeding the requested
    world's assumptions. *)

(** One function of a call cycle: its actual IR, selected equations and
    retained declaring context. *)
type member = {code : Functional_ir.t; equations : Graded.Kernel.thm list; context : Graded.Theory.t option}

val certify_group : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?syntax:Graded.Syntax_context.t -> Graded.Theory.t -> member list -> (t list, Problem.t list) result
(** Admit the functions of a call cycle together, one receipt for each in
    order. They run as one computation of the model, whose state holds one
    model list for each function and whose result likewise: a call of the
    [i]th function is the state whose [i]th list holds that function's own
    state alone, the tuple of its structural input and all its other
    parameters, and every other list is empty; the [i]th function's value is
    returned alone in the [i]th result list. A result found in another list
    is passed on unchanged, which evaluation never does, so no value of any
    type is invented. Each function's structural input is its first
    parameter of a datatype that its body matches. The inputs' datatypes are
    either sorts of one group declared together, whose joint induction
    proves the functions of each sort together, or all one datatype. Every
    call, of the function itself or of another of the cycle, passes a
    recursive field of the input its caller matched, a field of a sibling
    sort counting as recursive; calls are otherwise as {!certify} admits
    self calls, at a single level of fields. A local definition whose value
    makes no call is kept around the account of its body, and a call taking
    its local from outside that account is refused as an escape. A case,
    at the top of a step or exposed inside an application or selected
    operation, such as a case in the last operand of a conjunction, is split
    in the account with each branch's calls at that branch's own state.
    Exposing a case reorders only the execution account: generated code
    keeps the source's evaluation order. Every receipt binds the whole
    cycle, in order, and the same joint body. *)

val validate_group : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?syntax:Graded.Syntax_context.t -> Graded.Theory.t -> member list -> t list -> (unit, Problem.t list) result
(** Recheck the receipts of a call cycle against the actual selections of its
    functions, as {!validate} rechecks one. *)

val source : t -> Graded.Kernel.term

val group : t -> Graded.Kernel.term list
(** The functions admitted together, in order: the source alone for a
    function that calls only itself. *)

val equations : t -> Graded.Kernel.thm list
val body : t -> Graded.Kernel.term
(** The body abstracts the structural input, or the tuple of the input and its
    accumulators, and closes over the pass-through parameter variables. Both
    proof statements universally bind all parameters, with fixed parameters
    before the structural input. *)

val functional_induction : t -> Graded.Kernel.thm option
(** The checked and normalized functional-induction candidate used for a unary
    nonstructural call, if any; it is a proof input, not execution authority. *)

val totality : t -> Graded.Kernel.thm
val correctness : t -> Graded.Kernel.thm
(** [correctness] states that finite evaluation of the reconstructed body at
    every input returns exactly the actual source application's value.
    [totality] gives an actual finite evaluation at every input. Neither is a
    theorem about an OCaml/Rust runtime, representation or serialization. *)

(** {1 Guarded corecursion}

    A corecursive construction ({!Functional_ir.Construct}) needs no
    termination proof: a native call of it returns at once, and its layer
    is computed when first observed. It is admitted when every call of
    itself in its fields is guarded, its result only stored: no value
    field calls it; a recursive field is such a call, with arguments that
    do not call it, or a case or local definition whose scrutinee or bound
    value does not call it and whose results are guarded; a nested field
    holds such calls only among the arguments of datatype constructors,
    including as the body of a function such an argument stores, or as a
    partial call that its container's map applies, the map that the
    corecursor's computation law under that observation applies.
    Forcing a layer then forces no layer of the same construction, so each
    observation is computed by finitely many steps of its own. *)

type guarded

val guard : ?control:Graded.Search_control.t -> Functional_ir.t -> (guarded, Problem.t list) result
(** Check that the IR is a construction whose calls of itself are all
    guarded, refusing others with [export.recursion.guard]. *)

val validate_guarded : ?control:Graded.Search_control.t -> Functional_ir.t -> guarded ->
  (unit, Problem.t list) result
(** Recheck a receipt against the actual construction and its correspondence. *)

val guarded_source : guarded -> Graded.Kernel.term

(** {1 Partial functions}

    A [partial fun f] has no termination argument: the package declares
    [f : A → delay B] as the fixpoint of a step [f.step] on computations,
    with [f.converges] relating its convergence to the graph [f.graph] the
    equations describe. A native export runs the step as general recursion,
    [f x = f.step f x], which may diverge and agrees with [f.graph] where it
    returns. Such a function is admitted without a termination receipt, on
    its published definition, step and convergence laws alone; that native
    evaluation stands for convergence is an assumption the export names. *)

type partial = private {
  function_constant : Graded.Kernel.term;  (** [f], at its declared type. *)
  fixpoint : Graded.Kernel.term;  (** The fixpoint [f.def] takes of the step. *)
  step : Graded.Kernel.term;  (** [f.step]. *)
  converges : Graded.Kernel.term;  (** The convergence relation [⇓] of [f.converges]. *)
  graph : Graded.Kernel.term;  (** [f.graph]. *)
  definition : Graded.Kernel.thm;  (** [⊢ ∀xs. f xs = fixpoint (f.step) (xs)]. *)
  step_definition : Graded.Kernel.thm;  (** [⊢ ∀D i. f.step D i = body[D]]. *)
  convergence : Graded.Kernel.thm;  (** [⊢ ∀xs r. f xs ⇓ r ⇔ f.graph xs r]. *)
  unfold : Graded.Kernel.thm;  (** [⊢ ∀xs r. f xs ⇓ r ⇔ body[f] ⇓ r]. *)
}

val partial : ?control:Graded.Search_control.t -> ?world:Graded.World.t -> Graded.Theory.t -> Graded.Kernel.term ->
  (partial, Problem.t list) result
(** Admit a function declared by [partial fun], at its declared type, from
    the facts [f.def], [f.step.def], [f.converges] and [f.unfold] the package
    publishes beside it. Each is closed, admitted in the theory's signature
    and within [world], and has the shape above, recognised by its
    structure rather than by any library name: the definition applies one
    constant to [f.step] and the explicit arguments, the step's definition
    abstracts the computation [D] that stands for the recursive calls, and
    both laws state one convergence relation of [f]'s values, the second
    with [f.graph]. A constant without these facts, as a terminating [fun]
    is, or with facts of another shape, is refused with
    [export.recursion.partial]. *)
