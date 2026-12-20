(** Dependency-complete planning over immutable checked contexts. Planning
    reports executable metadata and admission, never successful compilation. *)
type state = Discovered | Selected | Admitted | Failed | Blocked
val state_name : state -> string

type event = { constant : Graded.Kernel.term; state : state;
               path : string list; implementation : (string * Equation_bundle.origin) option;
               normalisation : Source_normalisation.receipt option;
               view : string option;
               problems : Problem.t list }
val event_json : event -> Graded_wire.Json.t
val reference : Graded.Kernel.term -> Graded_wire.Json.t
type symbol = private {
  constant : Graded.Kernel.term;
  state : state;
  dependencies : Graded.Kernel.term list;
  path : string list;
  equations : Graded.Kernel.thm list;
  implementation : (string * Equation_bundle.origin) option;
  normalisation : Source_normalisation.receipt option;
  specialisation : Source_specialisation.receipt option;
  documentation : Graded.Documentation.t option;
  context : Graded.Theory.t option;
  (** Declaring context, retaining local matching interfaces; [None] when no
      retained theory declares the constant, as for a constant of the
      foundation (see {!Source_selection.declaring}). *)
  problems : Problem.t list;
  constructor : bool;
  generic : Graded.Kernel.term option;
  (** For a selected type instance of a declaration, the declaration's
      generic constant, planned alongside it so that one native item may run
      every instance ({!Functional_program.shared_instances}). It is not a
      dependency: a generic constant that fails is left out of the plan, and
      the instance keeps its own item. *)
}

type t = private {
  profile : Compatibility.t;
  roots : Graded.Kernel.term list;
  root_views : string option list;
  (** Canonical written views corresponding to roots, when a root is a
      checked locale specialisation. *)
  symbols : symbol list;
  contexts : Graded.Theory.t list;
  (** Checked source contexts retained for documentation of reachable types
      and constructors, including those behind private imports. *)
  mappings : Mapping.t;
  (** Exact generic mapping selection, revalidated before source recovery. *)
  operations : Functional_operation.selection;
  (** Exact source-operation selection, revalidated before operand-only discovery.
      With a view family selected it also discovers operations at the
      instances the plan reaches ({!Functional_operation.with_views}). *)
  inputs : Source_inventory.t option;
  (** Captured checked input provenance, when supplied by the caller. *)
  implementations : Equation_bundle.selection;
  (** Original explicit choices, before proof-producing source normalisation. *)
  problems : Problem.t list;
  (** Problems of the whole plan, which concern no single written root. *)
  unresolved : (string * Problem.t list) list;
  (** Written roots that select nothing, such as one naming an unknown
      theory or constant, in the order written, each with its own
      diagnostics. They describe no other root, so partial publication
      refuses only them ({!Partial_export}). *)
}

val build : ?control:Graded.Search_control.t -> ?on_event:(event -> unit) ->
  ?world:Graded.World.t -> ?max_symbols:int -> ?implementations:Equation_bundle.selection ->
  ?inputs:Source_inventory.t -> ?mappings:Mapping.t -> ?operations:Functional_operation.selection -> registry:Backend.t -> profile:string ->
  contexts:Graded.Theory.t list -> Graded.Theory.t -> string list -> t
(** Written roots resolve only in the given theory's namespace. A root
    [Theory.*] stands for every constant that the theory among [contexts] so
    named declares itself, except datatype constructors, propositions and
    the internal constants of a package's construction; private declarations
    are included. Repeated roots are planned once. A root may
    use [name : type] to select an exact value type of a declaration. The
    ordinary elaborator resolves its canonical registered class dictionaries;
    their checked specialisation receipt is retained. This grants no execution
    authority. A visible
    interpreted definition view is specialised only when its checked source
    equation and fixed constructor values pass [Source_specialisation].
    Dictionary-prefix and interpreted-view receipts are retained through
    functional recovery. A uniquely matching closed interpreted alias used by
    an equation is likewise discovered as a dependency only after its source
    specialisation is checked. Ambiguous aliases remain ordinary calls.
    [contexts]
    supplies declaration documentation and original local matching contexts from
    the checked import closure. A supplied input inventory must contain the
    actual checked theory and each context; same-named copies are refused with
    [export.provenance.context]. Its digests describe checked source snapshots,
    without certifying native code or providing cache authority.
    Selected source views are revalidated in the requested backend, signature
    and world; they provide no operation or execution authority.
    Repeated dependencies coalesce by declaration and type instance. A
    registered presentation also depends on the equality tests, one for each
    literal type, by which compiling it matches its literal patterns, though
    no clause names them. A selected type instance also plans its declaration's generic constant,
    kept only when admitted and selected for functional recovery as shared. Admission
    records the planner's fragment checks only, without semantic certification. A
    selected code bundle replaces the declaration's equations and dependency
    presentation; dependencies come from its actual instantiated terms. Bundle
    origins are retained in nodes and transition events. A
    missing implementation fails that node and blocks its dependants;
    independent roots continue. An exhausted budget returns a plan without
    roots whose only problem is [export.resource_limit], naming the budget and
    the written roots; control cancellation propagates. *)

val restrict : t -> (Graded.Kernel.term -> bool) -> t
(** [restrict plan keep] keeps the roots satisfying [keep] and exactly the
    symbols they reach through planned dependencies and generic constants. The kept nodes, their
    states and evidence are unchanged, so restricting a plan to admitted roots
    yields a successful plan without planning again. Unresolved roots select
    nothing and are dropped. *)

val problems : t -> Problem.t list
(** Every plan-level problem: those of the whole plan, then those of each
    unresolved root. *)

val successful : t -> bool
val json : t -> Graded_wire.Json.t
val text : t -> string
val functional_selection : t -> Functional_program.request
(** Preserve the selected equations, declaring contexts and provenance for
    independently checked functional source recovery. *)
