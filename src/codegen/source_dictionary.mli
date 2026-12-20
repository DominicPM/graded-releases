(** Nominal admission of closed, actually registered class dictionaries.
    This grants neither unfolding authority nor native execution evidence. *)
type t
type receipt
val create : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  contexts:Graded.Theory.t list -> Graded.Theory.t -> t
val admit : t -> Graded.Kernel.term -> (receipt, Problem.t list) result
(** Only saturated registered instance constants, recursively supplied with
    closed registered dictionaries, are accepted. Names and ordinary aliases
    provide no registration authority. Current signature/world checks apply. *)

val value : receipt -> Graded.Kernel.term
val instances : receipt -> Graded.Theory.instance_reduction list
val validate : t -> receipt -> (unit, Problem.t list) result
(** Recheck the actual value and retained registration evidence in the current
    catalogue; private declaring metadata must still be available. *)

val ground_instances : t -> Graded.Kernel.simple_type -> Graded.Kernel.term list
(** The registered instance constants declared at exactly this closed
    dictionary type, in canonical name order. Class coherence admits at most
    one; the list is a lookup, not admission evidence: {!admit} still
    retains the registration. *)

val computation_conversion : t -> Graded.Conversion.conversion
(** Rewrite every applied instance operation, such as a superclass coercion
    of a registered instance, by that instance's canonical computation
    equations, innermost first. Only registered, admitted equations are
    used; no definition body is unfolded. *)
