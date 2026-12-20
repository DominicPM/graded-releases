(** Checked correspondence between one selected binary source body and finite
    natural addition. This is source evidence, not native-operation authority. *)
type t

val create : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?implementations:Equation_bundle.selection -> ?contexts:Graded.Theory.t list ->
  Graded.Theory.t -> reference:Natural_reference.Addition.t ->
  Graded.Kernel.term -> (t, Problem.t list) result
(** Admit exactly one universally quantified equation [f a b = addition a b]
    over two distinct natural variables. The addition is the actual operation
    in the supplied, currently revalidated reference model. No rewriting,
    commutativity, helper unfolding or declaration-body fallback is used.
    A default named alias [f = addition] may first use the existing checked
    [Source_normalisation.eta_expand_alias]; its exact original choice and eta
    proof are retained. Explicit point-free choices are never transformed or
    replaced by declaration equations. Scan the original right side through
    lambdas for nominal self-use before any eta or beta, including a reflexive
    selection for the model addition itself.
    Explicit implementation choices retain priority, including refused ones.
    Dictionaries, partial/constructor patterns and extra quantifiers refuse. *)

val validate : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?implementations:Equation_bundle.selection -> ?contexts:Graded.Theory.t list ->
  Graded.Theory.t -> t -> (unit, Problem.t list) result
(** Re-resolve the exact original source choice and reconstruct the reference
    and derived theorem in the current signature and same requested world.
    A same-spelling declaration or changed equation/provenance cannot reuse it. *)

val source : t -> Source_selection.receipt
val reference : t -> Natural_reference.Addition.t
val normalisation : t -> Source_normalisation.receipt option
val world : t -> Graded.World.t
val rule : t -> Graded.Kernel.thm
(** Closed theorem [∀a b. ADD a b (f a b)] for the actual reference relation.
    It binds source input order and result, but says nothing about a native
    representation, overflow policy, compiler, runtime or serialized bytes. *)

val evidence : t -> Graded.Kernel.thm list
