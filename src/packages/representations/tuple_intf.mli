(** Public contract of the right-nested tuples built on the binary products
    of {!Product_representation}. *)
module type S = sig
  (** A tuple of [n] components is [x1] for one component and
      [pair x1 (tuple [x2; ...; xn])] for more, so its type is the
      right-nested product of the components' types.  There is no empty
      tuple; a client that needs one chooses its own unit.  Product types
      and the pairing and projection constants are recognised by their
      kernel identities, never by name. *)

  open Kernel

  (** The binary products the tuples are built from, with their laws. *)
  module Product : Product_representation_intf.S

  (** The product of two types. *)
  val product_type : simple_type -> simple_type -> simple_type

  (** The factors of a product type; fails on any other type. *)
  val dest_product_type : simple_type -> simple_type * simple_type

  (** The pair of two terms, at their types. *)
  val mk_pair : term -> term -> term

  (** The first projection of a term of product type. *)
  val mk_fst : term -> term

  (** The second projection of a term of product type. *)
  val mk_snd : term -> term

  (** The right-nested product of a nonempty list of types. *)
  val tuple_type : simple_type list -> simple_type

  (** The right-nested tuple of a nonempty list of terms. *)
  val tuple : term list -> term

  (** [project n i t]: component [i], counting from 0, of the tuple [t] of
      [n] components. *)
  val project : int -> int -> term -> term

  (** [projections n t]: the [n] components of the tuple [t], in order. *)
  val projections : int -> term -> term list

  (** [tuple_eta n t] is [⊢ tuple (projections n t) = t]. *)
  val tuple_eta : int -> term -> thm

  (** From [⊢ x_i = y_i] for each component, derive
      [⊢ tuple [x_1; ...] = tuple [y_1; ...]]; the list must be nonempty. *)
  val tuple_congr : thm list -> thm

  (** Reduce a chain of projections applied to a pair, innermost first,
      leaving the components themselves untouched: [⊢ fst (pair a b) = a],
      [⊢ snd (snd (pair a (pair b c))) = c], and so on.  Any other term is
      returned by reflexivity. *)
  val projection_conversion : term -> thm

  (** The laws that compute projections of pairs and compare pairs. *)
  val rewrites : thm list
end
