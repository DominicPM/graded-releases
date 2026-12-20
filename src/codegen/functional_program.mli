(** Dependency-complete functional recovery from a selected export plan. *)
type state = Recovering | Reifying | Source_certified | Checking_recursion
  | Recursion_certified | Recursion_refused | Failed | Blocked
type event = {
  constant : Graded.Kernel.term;
  state : state;
  recovery : Functional_lower.event option;
  requested_world : Graded.World.t;
  correspondence_world : Graded.World.t option;
  (** Actual world of the retained closed IR correspondence, absent before
      reification succeeds. A later dependency or execution failure does not
      erase it. This metadata confers no operational, native or byte proof. *)
  problems : Problem.t list;
}
type admission = Admitted | Rejected | Dependency_failed
type symbol = private {
  constant : Graded.Kernel.term;
  admission : admission;
  equations : Graded.Kernel.thm list;
  implementation : (string * Equation_bundle.origin) option;
  normalisation : Source_normalisation.receipt option;
  specialisation : Source_specialisation.receipt option;
  documentation : Graded.Documentation.t option;
  context : Graded.Theory.t option;
  constructor : bool;
  shared : bool;
  (** Selected only as the generic definition of a declaration whose type
      instances the program calls, so that one native item may run them
      (see {!shared_instances}). Such a symbol is left out of the program,
      without a problem, when it or what it calls cannot be admitted. *)
  problems : Problem.t list;
}
type request
val symbol : ?implementation:(string * Equation_bundle.origin) ->
  ?normalisation:Source_normalisation.receipt ->
  ?specialisation:Source_specialisation.receipt ->
  ?documentation:Graded.Documentation.t -> ?context:Graded.Theory.t -> ?shared:bool ->
  admission:admission -> constructor:bool -> equations:Graded.Kernel.thm list ->
  problems:Problem.t list -> Graded.Kernel.term -> symbol
(** A selected source symbol: an actual constant, or a constant at a closed
    prefix whose specialised equations start with that application. A
    specialised source must retain its checked specialisation receipt, which
    is revalidated before recovery and execution validation. *)

val request : roots:Graded.Kernel.term list -> symbols:symbol list ->
  problems:Problem.t list -> request
val request_with_contexts : contexts:Graded.Theory.t list -> roots:Graded.Kernel.term list ->
  symbols:symbol list -> problems:Problem.t list -> request
(** Untrusted implementation-selection inputs. Admission flags and constructor
    hints carry no proof authority; source recovery rechecks actual evidence.
    This boundary keeps source recovery independent of backend registration. *)

val with_original_selection : implementations:Equation_bundle.selection -> request -> request

val with_operations : Functional_operation.selection -> request -> request
(** Retain the exact immutable source-operation selection. Build and execution
    validation independently revalidate it; this grants no target capability. *)

val with_mappings : Mapping.t -> request -> request
(** Retain one generic mapping selection. [build] revalidates it against the
    current source signature, world and original selection before recovery;
    its protections restrict source expansion without granting type admission
    or native execution authority. Legacy requests select [Mapping.empty]. *)

val original_selection : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  Graded.Theory.t -> request ->
  (Graded.Kernel.term -> (Source_selection.receipt, Problem.t list) result) option
(** Build an original-equation query under the current world, signature, retained
    contexts and shared control. Only [with_original_selection] enables
    it; legacy manual requests have no provider. A query must name one admitted
    actual symbol and agree with its original equations and explicit choice.
    Normalised equations and derived-only projection evidence never replace an
    original selection. This provides no case or execution certificate. *)

type definition = private {
  symbol : symbol;
  code : Functional_ir.t;
  recursion : Functional_recursion.t option;
  corecursion : Functional_recursion.guarded option;
  (** The guardedness account of a corecursive construction that calls
      itself, which needs no termination receipt. *)
}
type item = private {
  symbol : symbol;
  state : state;
  definition : definition option;
  case_events : Functional_lower.case_event list;
  (** Chronological source-case events, retained even if recovery, expression
      lowering or a dependency subsequently fails. These describe individual
      operator proofs, independently of whole-item source certification. *)
  problems : Problem.t list;
}
type t = private {
  roots : Graded.Kernel.term list;
  items : item list;
  constructors : Graded.Kernel.term list;
  datatypes : Functional_ir.datatype list;
  codata : Functional_ir.codata list;
  (** Every codata instance that an admitted definition mentions. *)
  order : definition list;
  requires_recursion : Graded.Kernel.term list;
  recursion_problems : (Graded.Kernel.term * Problem.t list) list;
  problems : Problem.t list;
  theory : Graded.Theory.t;
  contexts : Graded.Theory.t list;
  world : Graded.World.t;
  mappings : Mapping.t;
  (** Same immutable selection supplied by the request, not a reconstructed
      external-only subset. Execution validation rechecks every entry. *)
  operations : Functional_operation.selection;
  (** Same immutable source-operation selection retained by every definition IR. *)
  implementations : Equation_bundle.selection option;
  (** Original choices retained for mapping-provider revalidation under the
      current validation control; absence does not invent a source selector. *)
  placements : Graded.Kernel.term list list;
  (** The recovered constants each explicit target placement selects
      together; empty until {!with_placements}. *)
}

type memo
(** Recoveries and recursion receipts already computed for declarations
    during one request, by the declaration's actual typed constant. *)

val memo : unit -> memo

val build : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?on_event:(event -> unit) -> ?memo:memo -> ?jobs:int -> Graded.Theory.t -> request -> t
(** Recover and reify each actual typed implementation the roots reach once,
    using its declaring matching context and the equations actually selected
    by the plan. A selected bundle supplies its own presentation; it never
    falls back to the original body. Source documentation and selection
    provenance remain on each symbol.

    The items are every symbol the selection did not admit, with its
    problems, and each implementation that the roots or those symbols reach.
    A recovered definition reaches each constant its IR references as a
    global. A symbol without IR, which the selection did not admit or whose
    recovery failed, reaches each selected symbol its selected equations
    name, so the helpers of a refused caller keep their source proofs. A type
    instance reached also reaches its shared generic definition (see
    {!shared_instances}). A selected implementation that nothing reaches,
    such as a case combinator whose every application the IR presents as a
    match, or the combinator of a local definition, is neither recovered nor
    an item, so its recovery can fail nothing.

    Each item is recovered from its own symbol alone, so up to [jobs]
    domains recover items at once, by default {!Graded.Theory_scheduler.default_jobs};
    a definition's recovery makes what it reaches ready at once, and neither
    the items nor the result depend on how many domains there are. Events
    of different items may interleave, but each event is whole.

    Independent items continue after ordinary failures. Missing implementation
    dependencies fail locally and block their transitive callers. Completed
    items have a terminal state, retaining any earlier source proof even when
    their dependency subsequently fails. Callback, cancellation and resource
    exceptions propagate unchanged.

    [order] is dependency-first, permitting only singleton self loops with an
    attached checked operational receipt. [requires_recursion] contains the
    remaining definitions and callers of their unproved cycles. Unsupported
    recursion preserves its separate source correspondence, with the actual
    admission diagnosis in [recursion_problems]. Declaring proof contexts remain
    attached to each selected symbol. Neither successful source recovery nor
    operational call-model evidence certifies native execution or bytes.

    With [memo], a declaration recovered or certified by an earlier build of
    the same request, against the same theory, world and selection, reuses
    that result and its case events instead of recomputing them; events are
    reported only when a result is computed. Execution validation still
    rechecks every reused receipt. *)

val with_placements : Graded.Kernel.term list list -> t -> t
(** The program with the recovered constants that each explicit target
    placement, such as a profile's symbol layout, selects together. A type
    instance that a placement selects without its generic definition keeps
    its own native item (see {!shared_instances}), since the shared generic
    item carries neither its requested name nor its parameter names. The
    placements grant no source or execution authority. *)

val shared_instances : ?control:Graded.Search_control.t -> t -> (Graded.Kernel.term * Graded.Kernel.term) list
(** Each declaration called at a type instance whose call runs the
    declaration's generic definition instead, paired with that generic
    constant. Both keep their recovered, checked definitions in [order]; the
    native code of the generic one is parametric in its type parameters, so
    one native item serves both. A root, a mapped operation, a member of a
    call cycle, an instance the generic definition itself calls, one whose
    parameters and leading lambdas differ from the generic one's, or one
    that a placement selects without its generic definition keeps its own
    item. *)

val runtime_order : ?control:Graded.Search_control.t -> t -> definition list
(** Definitions reached by actual IR global references from the selected roots,
    a shared instance being reached as its generic definition.
    Evidence-only dependencies remain in [order] for full operational admission,
    but do not become runtime calls merely because they justify an operation. *)

val runtime_operations : ?control:Graded.Search_control.t -> t -> Graded.Kernel.term list
(** Sources of operations occurring in runtime IR, plus runtime definition
    sources, which may themselves have external operation mappings. This does
    not remove or validate any operation or representation contract. *)

val successful : t -> bool
val mapping_context : ?control:Graded.Search_control.t -> t -> Mapping_entry.context
(** Rebuild the current mapping-validation context from the retained theory,
    world, declaring contexts and original implementation choices. An absent
    original selection remains absent. The supplied control is shared with
    subsequent provider validation and source queries. Constructing this context
    validates neither the program nor a mapping and grants no admission. *)

val acyclic : t -> bool
(** Whether the actual selected graph is acyclic, independently of recursion
    admission. A proved recursive implementation is still cyclic. *)

val validate_execution : ?control:Graded.Search_control.t -> t ->
  (unit, Problem.t list) result
(** Recheck every actual dependency and attached recursion receipt against the
    current private source body, selected equations, signature, world and
    declaring context before native lowering consumes them. Selected storage
    views are also revalidated; their backend remains attached for independent
    target checking. Unproved SCCs and
    their callers are refused. Every subtype representation and restriction
    is rechecked with {!Functional_ir.validate_subtypes}. This grants no
    native/byte certification. *)

val state_name : state -> string
val event_json : event -> Graded_wire.Json.t
