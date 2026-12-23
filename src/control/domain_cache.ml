[@@@warning "+4"]

(** The callbacks close over domain-local keys, never cached values. *)
let cleaners : (unit -> unit) list Atomic.t = Atomic.make []

let rec register clean =
  let before = Atomic.get cleaners in
  if not (Atomic.compare_and_set cleaners before (clean :: before)) then register clean

let clear () = List.iter (fun clean -> clean ()) (Atomic.get cleaners)
