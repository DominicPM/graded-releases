[@@@warning "+4"]

(** Whole lines on standard error; see the interface. *)

let sink : (string -> unit) option Atomic.t = Atomic.make None

(* Progress lines are for whoever reads them; a pipe whose reader has gone
   stops none of the work they report. Once it is gone, every later write,
   such as an exit handler's flush of a buffered formatter, goes nowhere
   rather than failing. *)
let lost () =
  match Unix.openfile Filename.null [Unix.O_WRONLY; Unix.O_CLOEXEC] 0 with
  | null -> Fun.protect ~finally:(fun () -> Unix.close null) (fun () -> Unix.dup2 ~cloexec:false null Unix.stderr)
  | exception Unix.Unix_error _ -> ()

let print text = match Atomic.get sink with
  | Some capture -> capture text
  | None -> (try prerr_string (text ^ "\n"); flush stderr with Sys_error _ -> lost (); (try flush stderr with Sys_error _ -> ()))

let with_sink capture action =
  let previous = Atomic.exchange sink (Some capture) in
  Fun.protect ~finally:(fun () -> Atomic.set sink previous) action
