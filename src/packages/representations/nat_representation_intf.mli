(** Public contract of an explicitly constructed theory. *)
module type S = sig
  (** Constructor properties needed to bootstrap datatype declarations,
      derived constructively without extending the kernel signature. *)

  open Kernel

  (** [⊢ ∀m n. Suc m = Suc n ⇒ m = n]. *)
  val suc_inj : thm

  (** [⊢ ∀n. Suc n ≠ Zero]. *)
  val suc_not_zero : thm

  (** [⊢ ∀m n. (Suc m = Suc n) = (m = n)], a rewrite. *)
  val suc_inj_eq : thm

  (** [⊢ ∀n. (Suc n = Zero) = ⊥], a rewrite. *)
  val suc_not_zero_eq : thm

  (** [⊢ ∀n. (Zero = Suc n) = ⊥], a rewrite. *)
  val zero_not_suc_eq : thm

  (** The numeral [Suc (... (Suc Zero))] with the given number of successors. *)
  val mk_numeral : int -> term

  (** The rewrites that decide equality between numerals. *)
  val peano_rewrites : thm list

  (** [⊢ ¬(j = k)] for the numerals of distinct [j] and [k], at [I]. *)
  val numeral_ne : int -> int -> thm

  (** Induction on the outermost universally quantified natural number. *)
  val induction_tactic : Tactics.tactic

  (** [⊢ ∀n. n = Zero ∨ (∃m. n = Suc m)], at [I]: every number is zero or a
      successor.  The kernel's [nat] is not a declared datatype, so nothing
      else supplies a cases theorem for it; the classical reasoner holds its
      split rule. *)
  val cases : thm

  (** The equations of the eliminator [nat.case : α → (ℕ → α) → ℕ → α],
      [⊢ ∀f1 f2. nat.case f1 f2 Zero = f1] and
      [⊢ ∀f1 f2 n. nat.case f1 f2 (Suc n) = f2 n], at [I]. *)
  val case_simps : thm list
end
