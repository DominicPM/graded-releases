(** The identity of one connection's session: the owner of the handles it
    creates ({!Research_handles}) and of its operations' places in the
    scheduler ({!Research_scheduler}). Only {!fresh} makes one, so an owner is
    never forged from a number, and none is made twice in a process. *)

type t = private int
(** An owner, which compares, hashes and prints as the number it was made
    with. *)

val fresh : unit -> t
(** An owner no earlier call returned. Raise [Invalid_argument] once the
    numbers are exhausted. *)
