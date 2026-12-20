(** Checked recovery of typed functional decision trees. No native semantics,
    evaluation termination or serialization claim follows from this receipt. *)
type expression = private {
  evaluation_relation : Graded.Kernel.term;
  node : node;
}
and node = Value of leaf | Match of matching
and leaf = private {value : Graded.Kernel.term; clause : int (** Zero-based source clause index. *)}
and matching = private {
  scrutinee : Graded.Kernel.term;
  test : bool;
  branches : branch list;
}
and branch = private {
  constructor : Graded.Kernel.term;
  fields : Graded.Kernel.term list;
  names : string list;
      (** A presentation name for each field: the name the source clauses
          reaching this branch agree on, or the field type's own name, such
          as [tree]. Names are hints; backends freshen them only on a clash. *)
  body : expression;
}
type t = private {
  source : Graded.Kernel.term;
  parameters : Graded.Kernel.term list;
  names : string list;
      (** Presentation names for the parameters, chosen as for branch fields. *)
  body : expression;
  correspondence : Graded.Kernel.thm;
  equations : Graded.Kernel.thm list;
  datatype_evidence : Graded.Kernel.thm list;
  distinctness : Graded.Constructor_distinctness.t list;
  (** The bases of the datatypes, each once, that derive their
      distinctness from an index. The proofs decide an equation of two of
      such a datatype's constructions by its procedure, which proves only
      the rule it needs; their rules are not among [datatype_evidence]. *)
  case_evidence : Graded.Kernel.thm list;
  (** Closed contractions of actual selected canonical case operators. *)
  self_reference : bool;
  nodes : int;
}
type case_state = Case_started | Case_certified | Case_failed
type case_event = private {
  constant : Graded.Kernel.term;
  state : case_state;
  origin : Equation_bundle.origin option;
  implementation : (string * Equation_bundle.origin) option;
  requested_world : Graded.World.t;
  equation_worlds : Graded.World.t list;
  proof_worlds : Graded.World.t list;
  problems : Problem.t list;
}
(** Descriptive source-case provenance. Identity is the actual typed callee.
    Selection metadata is absent until nominal binding succeeds. Certification
    covers this operator's contractions, before descending into its handlers;
    it does not certify the whole caller, termination, native code or bytes.
    Failure retains original resolution/certification diagnostics. Cancellation,
    resource exhaustion and callback exceptions propagate without fabricated
    failure events. *)

type event = Compiling_patterns | Recovering | Proving_leaf of {leaf : int; clause : int} | Certified
  | Case_recovery of case_event

val case_event_json : case_event -> Graded_wire.Json.t
(** Render the retained typed identity, actual selection provenance and proof
    worlds. This formatter adds no evidence or execution authority. *)

val compile : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?syntax:Graded.Syntax_context.t ->
  ?original_selection:(Graded.Kernel.term ->
    (Source_selection.receipt, Problem.t list) result) ->
  ?mappings:Mapping.t ->
  ?on_event:(event -> unit) ->
  ?presentation:Graded.Match_spec.t -> equations:Graded.Kernel.thm list ->
  Graded.Theory.t -> Graded.Kernel.term -> (t, Problem.t list) result
(** Recompile an untrusted rich presentation and prove
    [forall parameters result. body.evaluation_relation result iff
    result = source parameters] with the explicit selected equations and
    recorded constructor injectivity and exhaustion theorems, and constructor
    distinctness: a datatype's stated rules, or the procedure of one that
    derives its distinctness from an index, which proves only the rules the
    proof meets.
    Evaluation is the ordinary logical relation obtained from equality at leaves
    and existential constructor alternatives at matches; it needs no new
    declaration or pre-existing case combinator. The default
    presentation comes from the immutable executable registry; a proposed
    replacement must pass the same reconstruction. [syntax] may retain the
    declaration's local matching interfaces when they are private in an importing
    context; its signature is replaced by the current checked signature, and
    every retained theorem is independently admitted there. No ambient simplifier
    implementation selection is used. Constructor tests and sequential Boolean
    guards retain their actual typed symbols, branch order and field binders.

    Every node of the inputs, decision trees and retained terms charges the
    request control, which proof and pattern compilation share. World/nominal
    membership and closed evidence are checked. Cancellation/resource exhaustion
    propagate. Self references are exposed, not admitted as terminating native
    recursion. Leaves retain source terms for subsequent typed expression
    lowering; they are not strings or target-language fragments.

    [original_selection], when supplied, resolves the actual admitted callee's
    original equation choice and declaring context. It enables recovery of
    fully applied canonical cases occupying whole decision leaves, including
    tail-nested cases. Their contractions are independently certified from
    those exact equations, and a checked equivalence connects the expanded
    relation to the original recovered relation. Handler application uses only
    beta conversion. If the initial correspondence needs those constructor
    paths, recovery first proves a reflexive relation refinement and then
    certifies correspondence along the recovered paths against the same
    selected source equations. Errors preserve the original refusal; no registry fallback
    replaces an explicit choice. Absence disables this recovery. Cases inside
    applications, constructors and lambdas are not hoisted. Neither recovery nor
    its retained [case_evidence] grants recursive execution or native authority.
    [mappings] only restricts this recovery: any protected actual term or type
    in a candidate case leaves it ordinary source IR. Protection queries cover
    every operation and representation provider, including nested types and
    handler terms, following [Mapping.case_protections]: actual builtin
    external ABI representations retain ordinary source bodies, exact
    operation terms remain protected, and a presented type's cases become
    native matches on the target's own constructors. These queries grant no
    mapping admission or operation authority. The caller must separately run
    [Mapping.validate] with the actual current theory, world, request control
    and complete original implementation selection. This function cannot
    reconstruct that selection from the callee callback; the Program boundary
    owns its validation. *)

val refine : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?syntax:Graded.Syntax_context.t ->
  ?equations:Graded.Kernel.thm list -> Graded.Theory.t -> t -> Graded.Kernel.term ->
  (Graded.Kernel.thm, Problem.t list) result
(** Check a proposed source-language expression against the recovered source,
    proving [forall parameters. source parameters = proposal]. Additional
    equations must be closed, nominally admitted and within the selected world;
    the proposal may refer only to the receipt's parameters. This supplies a
    checked transformation hook, without selecting ambient simplifier rules or
    granting the proposal native, operational or termination authority. *)

val materialize : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?syntax:Graded.Syntax_context.t ->
  Graded.Theory.t -> t -> (Graded.Kernel.term * Graded.Kernel.thm, Problem.t list) result
(** When every split has a declared case combinator with checked executable
    equations, construct its source term and check it with [refine]. A datatype
    without such a combinator still supports relational recovery, but this
    optional materialization fails explicitly. *)

val lift : ?control:Graded.Search_control.t -> ?world:Graded.World.t -> Graded.Theory.t ->
  Source_quotient_lift.t -> (t, Problem.t list) result
(** Recover an operation specified by quotient lifting without a
    presentation: a single-branch split of each projected parameter by its
    quotient's projection, binding a representative, and the specified result
    at the leaf. The correspondence is proved from the specification and each
    quotient's [cases] law alone, so it holds at every representative an
    implementation may present; no injectivity of the projection is used. The
    retained equations are the specification, and the datatype evidence the
    [cases] laws. *)
