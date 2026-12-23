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
  val bindings : 'a t -> (key * 'a) list
  val of_seq : (key * 'a) Seq.t -> 'a t
  val filter : (key -> 'a -> bool) -> 'a t -> 'a t
  val filter_map : (key -> 'a -> 'b option) -> 'a t -> 'b t
  val union : (key -> 'a -> 'a -> 'a option) -> 'a t -> 'a t -> 'a t
  (** [union combine left right] keeps every node of [left] whose subtree
      the union leaves unchanged: where [right] has no key, or [combine]
      returns the left value physically for each key both have. A union with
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
