(** Checked constructor instances of original default source equations.
    This foundation neither unfolds helpers nor changes planner selection. *)
type t
type branch = private {
  constructor : Graded.Kernel.term;
  fields : Graded.Kernel.term list;
  equation : Graded.Kernel.thm;
}
type receipt = private {
  original : Source_selection.receipt;
  eta : Source_normalisation.receipt option;
  cases : Graded.Kernel.thm;
  branches : branch list;
  entry : Equation_bundle.entry;
}
val create : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?implementations:Equation_bundle.selection ->
  mappings:Mapping.t ->
  contexts:Graded.Theory.t list -> Graded.Theory.t -> t
(** Validate the immutable generic mapping selection with the exact original
    source selector. Source-protected types and all exact protected terms are
    opaque, including nested types and applied callable spines. Only actual
    builtin external ABI representations retain ordinary source bodies, as
    specified by [Mapping.source_protected_types]. Invalid mappings raise
    [Refusal.Refused] at construction and are revalidated before each specialisation.
    External contracts grant no proof authority. Separate storage selections
    are not consumed; checked kinds need their generic provider protection. *)

val specialise : t -> ?eta:Source_normalisation.receipt -> Graded.Kernel.term ->
  (receipt option, Problem.t list) result
(** Instantiate a single universally quantified unary equation at every actual
    typed constructor. A point-free original may use checked alias eta; a
    supplied eta receipt must equal that derivation of this exact original.
    Explicit choices, non-first-order signatures, protected views, additional
    quantifiers and constructor fields containing functions are left alone.
    Field quantifiers are retained, including potentially empty field types.
    Constructor coverage is witnessed by the admitted datatype cases theorem.
    No body evaluation, projection reduction or executable authority is added.
    Every node visited across source inspection and all generated branches
    charges the request control's step budget. *)

val validate : t -> receipt -> (unit, Problem.t list) result
(** Re-resolve the original selection and reconstruct every typed branch and
    coverage witness in the current signature/world and representation selection. *)

val json : ?control:Graded.Search_control.t -> receipt -> Graded_wire.Json.t
(** Describe retained typed identities, original selection origin, eta evidence
    and proof worlds. This does not revalidate a receipt against a new context
    or certify execution, native code or bytes. Diagnostic construction shares
    cancellation/work control and bounds depth to 128, expanded visits to 100000
    and retained string data to 1 MiB; type text is additionally capped at
    128 KiB per reference. No source location or fact name is inferred. *)
