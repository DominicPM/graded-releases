(** Public contract of an explicitly constructed theory. *)
module type S = sig
  (** The unit type: the comprehension type [{p:prop | p = ⊤}], whose single
      element represents [⊤].  Everything here is at grade [I]. *)

  open Kernel

  (** The type [Prelude.Unit.unit]. *)
  val unit_ty : simple_type

  (** The element [Prelude.Unit.Unit]. *)
  val unit_tm : term

  (** [⊢ Prelude.Unit.rep Prelude.Unit.Unit = ⊤]. *)
  val unit_rep : thm

  (** [⊢ ∀x:Prelude.Unit.unit. x = Prelude.Unit.Unit]. *)
  val unit_unique : thm

  (** The equation of the eliminator [Prelude.Unit.unit.case : α → unit → α],
      [⊢ ∀f1. Prelude.Unit.unit.case f1 Prelude.Unit.Unit = f1], at [I]. *)
  val case_simps : thm list
end
