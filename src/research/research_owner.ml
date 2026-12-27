(** Connection owners; see the interface. *)

type t = int

let issued = Atomic.make 0

let rec fresh () =
  let previous = Atomic.get issued in
  if previous = max_int then invalid_arg "research session IDs exhausted";
  if Atomic.compare_and_set issued previous (previous + 1) then previous + 1 else fresh ()
