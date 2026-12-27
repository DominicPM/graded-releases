(** Finite maps from interned theory names to values compared physically,
    as hash-consed big-endian Patricia trees: the ancestry closures of
    {!Theory}, which say which check of each theory an ancestry reaches.

    A name is interned once per process ({!intern}) as a small
    non-negative integer. Identifiers are allocated in the order names are
    first met, which differs between processes and between runs on several
    domains, so they never order anything a reader sees: they only key the
    maps.

    A tree's shape is determined by its keys, and every operation returns
    an argument physically where the result has the same contents, so maps
    built from shared parts keep sharing them. Nodes are hash-consed in a
    weak table that every domain shares, since a closure computed on one
    domain is joined on others, so equal maps are usually physically equal,
    and {!S.union} stops at physically equal subtrees: joining an ancestry
    costs what its imports' closures do not already share rather than its
    size. No result depends on sharing: physical equality is only ever a
    shortcut for the equality the contents have, and maps whose nodes are
    unshared, as those built before a table entry was collected are, are
    combined correctly by content. Nothing here is trusted. *)

val intern : string -> int
(** The identifier of a theory name in this process, allocated when the
    name is first interned. Safe to call from any domain. *)

val interned : string -> int option
(** The identifier of a theory name already interned, if it is: a name
    never interned is no key of any map. *)

(** A map's nodes. Leaves compare their values physically. *)
type 'value t = private
  | Empty
  | Leaf of { digest : int; key : int; value : 'value }
  | Branch of { digest : int; prefix : int; bit : int; zero : 'value t; one : 'value t }

module type S = sig
  type value

  type nonrec t = value t

  val empty : t

  val singleton : int -> value -> t

  val find_opt : int -> t -> value option

  val mem : int -> t -> bool

  val union : (value -> value -> unit) -> t -> t -> t
  (** [union meet left right] holds every key of either map, with the
      left map's value where both have one. Where the two values of a key
      are distinct physically, [meet] is called with the left's and the
      right's first, and may raise to refuse the union; it is called for
      every key whose two values the union compares, which are all the
      keys both maps have, except below subtrees they share physically,
      whose values are the same. The result is [left] itself where that
      has every key of [right], and keeps every subtree of either that the
      union leaves unchanged. *)

  val cardinal : t -> int

  val fold : (int -> value -> 'a -> 'a) -> t -> 'a -> 'a
  (** Over the bindings in increasing key order, which follows no order a
      reader sees. *)
end

module Make (Value : sig type t end) : S with type value = Value.t
