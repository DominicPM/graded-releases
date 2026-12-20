(** Finite sets as hash-consed little-endian Patricia trees over a hash of
    their elements, for the sets the kernel combines most often:
    declaration certificates and variable contexts.

    Elements of one hash share a leaf, sorted by the order of the
    elements, so distinct elements of one hash are kept apart.  The trees
    are canonical: a set has exactly one shape, every field of a node is
    determined by the elements below it, and equal sets are structurally
    equal.  Nodes are hash-consed in a weak table local to each OCaml
    domain, so equal sets built in one domain are usually physically equal,
    and {!union}, {!subset}, {!equal} and {!difference} stop at physically
    equal subtrees: their cost is bounded by the parts in which their
    arguments differ rather than by their size.  The table is weak, so a
    node no set refers to any more is collected, and it is never shared
    between domains, so it needs no synchronisation.

    No result depends on sharing or on hashing.  Physical equality is only
    ever a shortcut for an equality the contents also have: every operation
    is correct by content on sets whose nodes are not shared, whether they
    were built in another domain, outlived their table entries, or hold
    elements of one hash, and a hash function that is constant is merely
    slow. *)

(** The elements of a set. *)
module type Element = sig
  type t

  val compare : t -> t -> int
  (** A total order; elements it does not tell apart are the same element. *)

  val hash : t -> int
  (** A hash consistent with {!compare}: elements it does not tell apart
      hash alike.  Any integer will do: the set keys an element by the
      hash's non-negative bits only. *)

  val check : t -> t -> unit
  (** Called by {!S.union} on distinct elements of one hash, one from each
      argument; it may raise to refuse a set holding both.  Every two
      distinct elements of one hash that the union would hold together, one
      from each argument and with no element of the union between them in
      the order, are checked. *)
end

module type S = sig
  type elt

  type t

  val empty : t

  val digest : t -> int
  (** A hash of the set's contents, in constant time: equal sets have equal
      digests. *)

  val is_empty : t -> bool

  val singleton : elt -> t

  val mem : elt -> t -> bool

  val add : elt -> t -> t
  (** The set itself, physically, where it has the element already. *)

  val remove : elt -> t -> t
  (** The set itself, physically, where it lacks the element. *)

  val union : t -> t -> t
  (** One of the arguments, physically, where it contains the other, the
      first where both contain each other.  Raises what {!Element.check}
      raises. *)

  val subset : t -> t -> bool
  (** Whether every element of the first set is in the second. *)

  val equal : t -> t -> bool

  val difference : t -> t -> elt list
  (** The elements of the first set that are not in the second, in no
      particular order. *)

  val fold : (elt -> 'a -> 'a) -> t -> 'a -> 'a
  (** Over the elements in no particular order. *)

  val exists : (elt -> bool) -> t -> bool

  val elements : t -> elt list
  (** The elements, ordered by {!Element.compare}. *)

  val of_list : elt list -> t
end

module Make (E : Element) : S with type elt = E.t
