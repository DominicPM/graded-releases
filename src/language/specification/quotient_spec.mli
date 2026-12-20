(** A quotient presentation, before any logical declaration. Constructing
    this value declares nothing and proves nothing. *)
type t = {
  name : Ident.t;  (** The quotient type. *)
  projection : Ident.t;  (** The map sending an element to its class. *)
  parameters : string list;
  relation : Kernel.term;
}
(** The relation must be closed, of type [host → host → prop]. Every free
    type variable of the relation must occur exactly once in [parameters],
    whose order determines the new type constructor's argument order, as for
    a comprehension. *)

val host : t -> Kernel.simple_type
(** The type the relation compares, whose classes the quotient's elements
    are. Refuses ({!Refusal.Refused}) unless the relation has type [host → host → prop]. *)

val check : t -> unit
(** Validate the presentation, refusing it with {!Refusal.Refused} and a legible message: a
    relation of the wrong type, a free variable in it, or parameters that do
    not name exactly its type variables. *)

val statement : Kernel.term -> Kernel.term
(** [statement r] is [(∀x. r x x) ∧ (∀x y. r x y ⇒ r y x) ∧
    (∀x y z. r x y ⇒ r y z ⇒ r x z)], with [r] applied as written: when [r]
    is an abstraction the applications are left unreduced. *)

val obligation : t -> Kernel.term
(** The equivalence obligation: {!statement} of the relation, beta-normal.

    The three properties are stated explicitly rather than through a
    library constant such as [Relation.Basic.equivalence], so that
    the package depends on no library theory. Unfolding [equivalence],
    [reflexive], [symmetric] and [transitive] produces exactly this
    conjunction, so a library proof [h] of [equivalence r] discharges it as
    [h[simplified equivalence.def reflexive.def symmetric.def
    transitive.def]]. Checks the presentation first. *)
