[@@@warning "+4"]

(** Whole lines on standard error; see the interface. *)

let sink : (string -> unit) option Atomic.t = Atomic.make None

let print text = match Atomic.get sink with
  | Some capture -> capture text
  | None -> prerr_string (text ^ "\n"); flush stderr

let with_sink capture action =
  let previous = Atomic.exchange sink (Some capture) in
  Fun.protect ~finally:(fun () -> Atomic.set sink previous) action
