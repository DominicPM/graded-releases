(** Products of independently certified containers, without selecting values
    from disabled positions or assuming their fixed fields inhabited.
    The generated position equations reconstruct maps and observation
    principles componentwise. *)
type t = private {
  container : Container.t;
  left : Container.t;
  right : Container.t;
  positions : Datatype.t;
  left_position : Kernel.term;
  right_position : Kernel.term;
  equations : Kernel.thm list;
}

val related_equation : tuple:(module Tuple.S) -> ?target:Kernel.simple_type -> t -> Kernel.thm
(** [⊢ ∀R left right. related R left right = (related_left R (fst left)
    (fst right) ∧ related_right R (snd left) (snd right))]: lifting a
    relation to a product is precisely lifting it to both factors. The
    relation is to [target], by default the live parameter. *)

val member_equation : tuple:(module Tuple.S) -> t -> Kernel.thm
(** [⊢ ∀y value. member y value = (member_left y (fst value) ∨
    member_right y (snd value))], with membership stated by
    {!Container.member} at the product and at both factors. *)

module Make (_ : Datatype.Package) (_ : Tuple.S) : sig
  val make : Environment.t -> name:Ident.t -> Container.t -> Container.t -> t
  (** The two presentations must use the same live type parameter. *)
end
