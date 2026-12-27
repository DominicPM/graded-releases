(** Persistent ordered maps whose unions and transformations share the
    structure of what they are built from: a union keeps every subtree of
    its left side that the right adds nothing to, so maps joined from others
    that hold much in common, as an importer's registries join its imports',
    cost new nodes only along the paths to what is new. Nodes have no
    history or parent links: dropping a version releases every node not
    reachable from another live version or a scoped mapper. *)
module Make (Key : Map.OrderedType) : sig
  type key = Key.t
  type +'a t
  val empty : 'a t
  val is_empty : 'a t -> bool
  val add : key -> 'a -> 'a t -> 'a t
  val find : key -> 'a t -> 'a
  val find_opt : key -> 'a t -> 'a option
  val mem : key -> 'a t -> bool
  val iter : (key -> 'a -> unit) -> 'a t -> unit
  val fold : (key -> 'a -> 'b -> 'b) -> 'a t -> 'b -> 'b
  val exists : (key -> 'a -> bool) -> 'a t -> bool
  val for_all : (key -> 'a -> bool) -> 'a t -> bool
  val find_first_opt : (key -> bool) -> 'a t -> (key * 'a) option
  (** The binding of the least key at which a predicate monotone in the key
      holds, as {!Stdlib.Map.S.find_first_opt}. *)

  val remove : key -> 'a t -> 'a t
  val update : key -> ('a option -> 'a option) -> 'a t -> 'a t
  (** A map that already has the binding asked for, or lacks the key
      removed, is returned itself, as by {!add}. *)

  val map : ('a -> 'b) -> 'a t -> 'b t
  val bindings : 'a t -> (key * 'a) list
  val of_seq : (key * 'a) Seq.t -> 'a t
  val difference : 'a t -> 'a t -> 'a t
  (** [difference left right] is the entries of [left] whose keys [right]
      lacks. A subtree the two share physically is dropped without being
      visited, so a map built from [right] by [n] insertions costs about
      [n log] of its size, not a lookup for each of its entries. *)

  val fold_changes : (key -> 'a option -> 'a option -> 'b -> 'b) -> 'a t -> 'a t -> 'b -> 'b
  (** [fold_changes f left right initial] folds [f key in_left in_right], in
      increasing key order, over the keys at which the two maps differ: those
      only one has, and those both have with physically different values. As
      for {!difference}, a subtree the two share physically is passed over
      without being visited. *)

  val filter : (key -> 'a -> bool) -> 'a t -> 'a t
  val filter_map : (key -> 'a -> 'b option) -> 'a t -> 'b t
  val union : (key -> 'a -> 'a -> 'a option) -> 'a t -> 'a t -> 'a t
  (** [union combine left right] keeps every node of [left] whose subtree
      the union leaves unchanged: where [right] has no key, or [combine]
      returns the left value physically for each key both have. The pieces
      of [right] that splitting leaves whole are kept too, so whichever side
      is the larger, the entries the smaller adds cost new nodes only along
      their paths. A union with
      a map that adds nothing is [left] itself, and one to which [left]
      adds nothing, as [combine] keeps the right value, is [right] itself:
      either is found by lookups alone, which build nothing.
      [combine key value value] must be [Some value], so that a map joined
      with itself is that map, which the union returns without visiting it.
      [combine] may be called more than once on a key, so it must not have
      effects; a conflict it refuses by raising any exception that is not a
      control exception ({!Control_exception.is_control}) is raised by the
      union as the splitting would meet it, whichever side's check runs
      first.  Cancellation and exhausted budgets propagate from either. *)

  val includes : (key -> 'a -> 'a -> bool) -> 'a t -> 'a t -> bool
  (** [includes holds large small] is whether [large] has every key of
      [small], with [holds key in_large in_small] true of the two values. A
      subtree the two share physically is passed over without being
      visited, so [holds] must be true of a value and itself; where [large]
      was built from [small] by [n] insertions the test costs about [n log]
      of its size, not a lookup for each entry of [small]. *)

  val map_shared : ('a -> 'a) -> ('a t -> 'a t)
  (** One partial application maps each distinct input node once, retaining
      subtree sharing across versions and retaining nodes whose values are
      unchanged by physical identity. It owns its memo and must be released
      after the batch. For [n] single-key updates, visiting and allocating
      their shared trees costs [O(n log n)], rather than [O(n squared)]. *)

  val hash : 'a t -> int
  (** Constant-time cache hash, independent of keys and values. Equality of
      hashes establishes nothing about the maps or their logical content. *)
end
