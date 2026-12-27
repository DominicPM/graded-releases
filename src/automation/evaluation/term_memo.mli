(** Memos keyed by terms whose answers do not depend on collection or on
    the run.

    The work a proof is charged decides whether it succeeds, so a memo
    consulted during a computation must answer alike whatever the collector
    has reclaimed, and whatever hashes the declarations of this run were
    given. A memo keeps three layers. Its recent layer holds strongly the
    entries of the latest keys written, a fixed number of them, the oldest
    giving way first, and finds a key by the memo's equality. Its retained
    layer holds strongly, for as long as the memo lives, the entries the
    caller asked it to retain, such as results that were expensive to
    compute, up to a fixed number of them, and finds a key by the memo's
    equality too. Its live layer holds every entry while its key is
    reachable, and finds a key by physical identity alone: a key that the
    caller holds is reachable, so its entry is there, while an equal key
    built apart may have been collected or not, so the live layer never
    answers for it. What a memo answers therefore depends only on the keys
    met, the entries retained and their order, and what it holds strongly
    is bounded by its recent and retained entries. *)

open Kernel

(** How a memo compares two distinct keys. *)
module type Equality = sig
  val equal : term -> term -> bool
end

module type S = sig
  type 'a t

  val create : ?recent:int -> ?retained:int -> unit -> 'a t
  (** A memo keeping the entries of the latest [recent] keys, by default
      [2{^16}], strongly, and those of at most [retained] keys that the
      caller retains ({!retain}), by default none. *)

  val find_opt : 'a t -> term -> 'a option
  (** The value of the recent or else the retained entry of a key equal to
      the key, or else of the live entry of the key itself. An entry found
      in either of the last two layers becomes recent again. *)

  val replace : 'a t -> term -> 'a -> unit
  (** Record a key's value in the recent and live layers. A retained entry
      of an equal key, which {!find_opt} answers before a caller computes the
      value again, stays as it is. *)

  val retain : 'a t -> term -> 'a -> unit
  (** Record a key's value as {!replace} does, and retain it unless the
      memo retains as many entries as it keeps already, which stay. *)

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
