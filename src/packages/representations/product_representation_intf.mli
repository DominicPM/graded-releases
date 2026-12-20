(** Public contract of an explicitly constructed theory. *)
module type S = sig
  (** Binary products, derived without any product axiom (Proposition 7.1).
      [α × β] is the comprehension type of the singleton relations
      [E a b = λx y. x = a ∧ y = b] in [α → β → prop]; pairing and the
      projections are introduced by unique specification.  Everything here is
      at grade [I], whether or not a factor is empty. *)

  open Kernel

  (** The type [α × β]. *)
  val prod_ty : simple_type

  (** The constant [Prelude.Product.pair : α → β → α × β]. *)
  val pair_tm : term

  (** The constant [Prelude.Product.fst : α × β → α]. *)
  val fst_tm : term

  (** The constant [Prelude.Product.snd : α × β → β]. *)
  val snd_tm : term

  (** [⊢ ∀a b. Prelude.Product.rep (Prelude.Product.pair a b) = E a b]. *)
  val pair_rep : thm

  (** [⊢ ∀p. ∃w. Prelude.Product.rep p = E (Prelude.Product.fst p) w]. *)
  val fst_spec : thm

  (** [⊢ ∀p. ∃u. Prelude.Product.rep p = E u (Prelude.Product.snd p)]. *)
  val snd_spec : thm

  (** [⊢ ∀a b. Prelude.Product.fst (Prelude.Product.pair a b) = a]. *)
  val fst_pair : thm

  (** [⊢ ∀a b. Prelude.Product.snd (Prelude.Product.pair a b) = b]. *)
  val snd_pair : thm

  (** [⊢ ∀p. Prelude.Product.pair (Prelude.Product.fst p) (Prelude.Product.snd p) = p]. *)
  val pair_eta : thm

  (** [⊢ ∀a b a' b'. (Prelude.Product.pair a b = Prelude.Product.pair a' b') = (a = a' ∧ b = b')]. *)
  val pair_inj_eq : thm

  (** Every product is a pair: [∀p. ∃a b. p = Prelude.Product.pair a b]. *)
  val cases : thm

  (** [∀P. (∀a b. P (Prelude.Product.pair a b)) ⇒ ∀p. P p]. *)
  val induction : thm

  (** [⊢ ∀f p. Prelude.Product.uncurry f p = f (Prelude.Product.fst p) (Prelude.Product.snd p)]:
      the definition of the product's eliminator, by projections. *)
  val uncurry_def : thm

  (** [⊢ ∀f a b. Prelude.Product.uncurry f (Prelude.Product.pair a b) = f a b],
      the eliminator's equation, a simplification rule. *)
  val uncurry_pair : thm

  (** The product type of the given factors. *)
  val mk_product_type : simple_type -> simple_type -> simple_type

  (** Pair two terms, inferring both factor types. *)
  val mk_pair : term -> term -> term
end
