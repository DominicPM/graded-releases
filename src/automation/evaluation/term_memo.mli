(** Memos keyed by terms whose answers do not depend on collection or on
    the run.

    The work a proof is charged decides whether it succeeds, so a memo
    consulted during a computation must answer alike whatever the collector
    has reclaimed, and whatever hashes the declarations of this run were
    given. A memo keeps two layers. Its recent layer holds strongly the
    entries of the latest keys written, a fixed number of them, the oldest
    giving way first, and finds a key by the memo's equality. Its live layer
    holds every entry while its key is reachable, and finds a key by
    physical identity alone: a key that the caller holds is reachable, so
    its entry is there, while an equal key built apart may have been
    collected or not, so the live layer never answers for it. What a memo
    answers therefore depends only on the keys met and their order, and
    what it holds strongly is bounded by its recent entries. *)

open Kernel

(** How a memo compares two distinct keys. *)
module type Equality = sig
  val equal : term -> term -> bool
end

module type S = sig
  type 'a t

  val create : ?recent:int -> unit -> 'a t
  (** A memo keeping the entries of the latest [recent] keys, by default
      [2{^16}], strongly. *)

  val find_opt : 'a t -> term -> 'a option
  (** The value of the recent entry of a key equal to the key, or else of
      the live entry of the key itself, which then becomes recent again. *)

  val replace : 'a t -> term -> 'a -> unit
  (** Record a key's value in both layers. *)

  (** The recent layer alone: a memo of the latest entries, bounded however
      long it is used. *)
  module Recent : sig
    type 'a t

    val create : int -> 'a t
    (** A memo of the entries of the latest [count] keys written. *)

    val find_opt : 'a t -> term -> 'a option
    (** The value of the entry of a key equal to the key. *)

    val replace : 'a t -> term -> 'a -> unit
    (** Record a key's value. A key not already recent becomes the latest,
        and the oldest gives way if there are [count] already. *)
  end
end

module Make (_ : Equality) : S
