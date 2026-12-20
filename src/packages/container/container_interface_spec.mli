(** The public operations of a datatype interface registration. *)
type t = {
  datatype : Ident.t;
  mapping : Kernel.term;
  lifting : Kernel.term;
  member : Kernel.term;
  every : Kernel.term;
  invariance : Kernel.thm option;
  equal_by : Kernel.term option;
      (** A test of two values through a test of their elements,
          [(α → β → τ) → F α → F β → τ], by which a datatype stored in the
          container derives its equality. *)
  compare_by : Kernel.term option;
      (** A lexicographic comparison of two values through a comparison of
          their elements, [(α → β → τ → τ) → F α → F β → τ → τ], whose last
          argument settles equal values, by which a datatype stored in the
          container derives its order. *)
  total : Kernel.term option;
      (** The total of a value's elements, [F ν → ν], by which a datatype
          stored in the container derives its size. *)
}
(** The public operations of a datatype interface, before certification:
    its map, its relation lift, its membership [α → T α → prop] and its
    universal predicate [(α → prop) → T α → prop]. Their equations are
    supplied separately; names alone certify nothing. A comprehension of a
    certified type, named by [datatype] too, also supplies the invariance of
    its predicate under the host's public map, [⊢ ∀f v. P (map f v) = P v],
    and its operations are checked through its representation instead of by
    induction.

    The optional operations [equal_by], [compare_by] and [total] are
    constants, recorded with the supplied facts that mention them; a
    derivation that uses one recognises the laws it needs among those facts
    by their shapes, and refuses a container without the operation. *)
