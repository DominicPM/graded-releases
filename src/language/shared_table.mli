(** Persistent tables by name whose equal parts are one object, however each
    table came to be built.

    The tables of a library's theories overlap almost entirely: a theory
    joins what its imports export, which is mostly what the theory beside it
    joins too, but it joins them afresh, so that persistence alone shares
    nothing between the two. Here a table is a Patricia tree over the hashes
    of its names, whose shape its entries alone determine, and its nodes are
    hash-consed: a table takes storage for the parts no live table has, and
    two tables of the same entries are physically equal.

    The nodes are found through a weak table, so that sharing keeps nothing
    alive, and one lock guards it for every domain, so that theories checked
    in different domains share too. *)

module type Value = sig
  type t

  val same : t -> t -> bool
  (** Whether one value may stand for another in a shared table: physical
      equality, or for values without identity any equality that implies
      they are interchangeable. *)
end

module Make (Value : Value) : sig
  type t

  val empty : t

  val digest : t -> int
  (** A hash of the names in the table, kept with it. *)

  val find_opt : string -> t -> Value.t option

  val mem : string -> t -> bool

  val add : string -> Value.t -> t -> t
  (** The table with the name given this value, in place of any it had. *)

  val union : (string -> Value.t -> Value.t -> Value.t) -> t -> t -> t
  (** The entries of both tables. For a name whose values in the two are not
      {!Value.same} the function is given the name, the first table's value
      and the second's, and answers the value to keep. *)

  val filter : (string -> Value.t -> bool) -> t -> t
  (** The entries that satisfy the predicate: the table itself where all do. *)

  val revise : (string * Value.t) list -> t -> t
  (** The table of exactly these entries, the last of a name standing,
      reached by changing the given one: what it already holds is found
      rather than built, so that the result costs little where the two
      nearly agree. *)

  val fold : (string -> Value.t -> 'a -> 'a) -> t -> 'a -> 'a
  (** Over the entries in an unspecified order, which the entries determine. *)

  val bindings : t -> (string * Value.t) list
  (** The entries in the order of their names: a fresh list on each call. *)
end
