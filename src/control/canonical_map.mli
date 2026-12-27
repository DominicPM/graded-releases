(** Persistent maps whose shape is fixed by the keys they hold, whatever the
    order or history of the insertions and unions that built them: big-endian
    Patricia tries on a nonnegative integer index of each key. A map holding
    the keys of one range of indices keeps them in one subtree, and a union
    keeps every subtree of either side that the other side adds nothing to,
    so maps joined from others that hold much in common, as an importer's
    registries join its imports', share those subtrees physically, and a
    later union passes over each shared subtree without visiting it. Unlike
    a balanced tree's, no union or insertion rebuilds a subtree it leaves
    unchanged to rebalance it, so the sharing survives every later join.

    The order of traversal is that of the indices, which a client chooses for
    identity rather than meaning: a client that shows or reports entries
    sorts them in an order of its own. *)
module Make (Key : sig
    type t
    val index : t -> int
    (** A nonnegative integer, the same for every two keys a client treats as
        one and different for every two it does not. The index fixes the shape
        of a map; it need not be stable across processes, provided no map's
        shape is written out. *)
  end) : sig
  type key = Key.t
  type +'a t
  val empty : 'a t
  val is_empty : 'a t -> bool
  val add : key -> 'a -> 'a t -> 'a t
  (** A map that already binds the key to the value physically is returned
      itself. Raises [Invalid_argument] if the key's index is negative. *)

  val find_opt : key -> 'a t -> 'a option
  val fold : (key -> 'a -> 'b -> 'b) -> 'a t -> 'b -> 'b
  (** Folds over the bindings in increasing order of their keys' indices. *)

  val union : (key -> 'a -> 'a -> 'a) -> 'a t -> 'a t -> 'a t
  (** [union combine left right] binds each key of either map, to
      [combine key in_left in_right] where both bind it. A subtree the two
      share physically is kept without being visited, so [combine key value value] must be [value]; [combine] is
      called exactly once for each other key both bind, in increasing order
      of index. Every subtree of [left] or [right] that the union leaves
      unchanged is kept physically, [left]'s first: a union to which [right]
      adds nothing is [left] itself, and one to which [left] adds nothing is
      [right] itself, and building it allocates nothing. *)

  val includes : (key -> 'a -> 'a -> bool) -> 'a t -> 'a t -> bool
  (** [includes holds large small] is whether [large] binds every key of
      [small], with [holds key in_large in_small] true of the two values. A
      subtree the two share physically is passed over without being visited,
      so [holds] must be true of a value and itself. *)
end
