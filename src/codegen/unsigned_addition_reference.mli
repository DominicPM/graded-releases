(** Source-to-representation correspondence for unsigned modular addition.
    This grants no native arithmetic, overflow or target-emission authority. *)
type t

val create : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?implementations:Equation_bundle.selection -> ?contexts:Graded.Theory.t list ->
  Graded.Theory.t -> entry:Graded.Native_mapping_registry.entry ->
  Graded.Kernel.term -> (t, Problem.t list) result
(** The supplied operation is a binary constant or that actual constant
    applied to exactly its declared, closed registered dictionary prefix.
    [Source_specialisation] admits and retains the latter; ordinary closed
    arguments and aliases cannot substitute for registered dictionaries.
    Revalidate the ground unsigned package and actual original source choice.
    Canonical instance computations may rewrite the selected right side via
    [Source_normalisation]; checked application/beta may saturate a function
    equality. The resulting body must be exactly
    [f x y = decode (addition (encode x) (encode y))], in that argument order.
    A natural implementation alias extracted from that exact body may instead
    supply its retained [Source_addition_reference] proof. No operation name
    authorizes a rewrite; original alias selection, eta and finite reference
    evidence must all revalidate. Direct model addition needs no alias receipt.
    Every node of the candidate traversal of the normalized body charges the
    shared request allowance.
    Scan the original right side through lambdas for self-use before any beta.
    No helper definition, theorem-name dispatch or declaration fallback is used. *)

type refusal =
  | Not_addition of Problem.t list
      (** The candidate itself is refused: it has no selectable source
          equation or dictionary specialisation, its equation does not have
          the addition shape above, or the checked proof of a natural alias
          fails. These depend only on the candidate and its checked source. *)
  | Failed of Problem.t list
      (** Any other failure, such as an invalid package, an unavailable
          reference model, a failed normalisation or an internal check. *)
(** Why {!attempt} gave no receipt. Cancellation and exhausted budgets are
    neither: they propagate as exceptions. *)

val attempt : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?implementations:Equation_bundle.selection -> ?contexts:Graded.Theory.t list ->
  Graded.Theory.t -> entry:Graded.Native_mapping_registry.entry ->
  Graded.Kernel.term -> (t, refusal) result
(** {!create}, telling a refused candidate from a failure. A caller that
    tries candidates by shape may pass over only [Not_addition]. *)

val validate : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?implementations:Equation_bundle.selection -> ?contexts:Graded.Theory.t list ->
  Graded.Theory.t -> entry:Graded.Native_mapping_registry.entry -> t ->
  (unit, Problem.t list) result
(** Require the same immutable package, world and original implementation
    choice, then reconstruct every normalisation and kernel proof. Entry or
    width changes, even for the same printed source type, require a new receipt. *)

val source : t -> Source_selection.receipt
val operation : t -> Graded.Kernel.term
val specialisation : t -> Source_specialisation.receipt option
val entry : t -> Graded.Native_mapping_registry.entry
val normalisation : t -> Source_normalisation.receipt option
val reference : t -> Natural_reference.Addition.t
val addition_alias : t -> Source_addition_reference.t option
val world : t -> Graded.World.t
val rule : t -> Graded.Kernel.thm
(** Closed equation [∀x y. encode (f x y) = remainder
    (addition (encode x) (encode y)) (powers_of_two width_numeral)]. The
    constructor-anchored model, original-width equality and all representation
    laws remain evidence. No unbounded natural is identified with a word. *)

val evidence : t -> Graded.Kernel.thm list
