(** Attempts of bounded operations; see the interface. *)

type t = {id : int; abandoned : bool Atomic.t}

let issued = Atomic.make 0

let create () = {id = Atomic.fetch_and_add issued 1; abandoned = Atomic.make false}
let identity attempt = attempt.id
let abandoned attempt = Atomic.get attempt.abandoned
let abandon attempt = Atomic.compare_and_set attempt.abandoned false true

let running = Domain.DLS.new_key (fun () -> None)
let current () = Domain.DLS.get running
let set_current attempt = Domain.DLS.set running attempt
