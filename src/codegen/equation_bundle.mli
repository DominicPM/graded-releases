(** Named, immutable choices of checked code equations. Bundles propose
    implementations; they do not certify coverage, termination or extraction. *)
type origin = { label : string; source : Graded.Source.range option }
type entry = private {
  constant : Graded.Kernel.term;
  equations : Graded.Kernel.thm list;
  terms : Graded.Kernel.term list;
  origin : origin;
}
val entry : Graded.Kernel.signature -> constant:Graded.Kernel.term ->
  equations:Graded.Kernel.thm list -> origin:origin -> (entry, Problem.t list) result
(** Equations must be signature-admitted, have no hypotheses or variable
    context, and be universally quantified equations/conjunctions with this
    actual typed constant at every head. The constant may instead be a
    constant applied to closed leading arguments, such as a specialised
    dictionary prefix; every equation then starts with exactly that
    application, and its arguments are the ones after it. Logical side conditions are refused
    by this initial interface: they are not executable guards. Branch order is
    retained. No ambient simplifier registration is consulted. *)

val presentation : ?control:Graded.Search_control.t -> ?context:Graded.Ident.t list ->
  Graded.Syntax_context.t -> entry -> (Graded.Match_spec.t, Problem.t list) result
(** Recover a typed variable/constructor presentation from the actual selected
    equations, retaining their order. A constructor pattern is a datatype
    constructor or a codata view's constructor ({!Graded.Codata_view}), which
    the pattern compiler analyses through the view's case combinator.
    Arbitrary applications and nonlinear patterns are refused. The presentation is a proposal, not coverage,
    termination or source correspondence evidence; [Functional_lower] must
    reconstruct the latter. No original declaration body is substituted for
    the selected implementation. *)

type t
val make : name:string -> entry list -> (t, Problem.t list) result
val name : t -> string
val entries : t -> entry list

val of_facts : ?source:Graded.Source.range -> name:string -> Graded.Theory.t ->
  constant:string -> facts:string list -> (t, Problem.t list) result
(** Resolve written constants and theorem groups through the checked theory's
    namespace. The origin's label is the canonical fact names; its source is
    [source], the configuration that selects them, when given, and otherwise
    the first fact's own origin, so that refusals and conflicts are reported
    where the selection was made. Private names remain private; duplicate
    fact groups are diagnosed. *)

type selection
val empty : selection
val select : t list -> (selection, Problem.t list) result
(** Duplicate bundle names and overlapping declaration identities fail,
    including equal equations selected through different bundles. There is no
    implicit precedence. Names in another nominal signature do not overlap. *)

type instance = private {
  bundle : string;
  constant : Graded.Kernel.term;
  equations : Graded.Kernel.thm list;
  terms : Graded.Kernel.term list;
  origin : origin;
}
val resolve : Graded.Kernel.signature -> selection -> Graded.Kernel.term ->
  (instance option, Problem.t list) result
(** Instantiate the selected equation scheme at the actual requested constant.
    An incompatible type instance fails instead of falling back to the
    declaration equations. The caller still admits worlds and reconstructs
    source correspondence for its actual selected program. *)
