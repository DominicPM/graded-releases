[@@@warning "+4"]

(** Preserve callback failures across source-diagnostic handlers. *)
exception Raised of exn * Printexc.raw_backtrace

type poll_owner = unit ref
let poll_owner () = ref ()
exception Poll_failure of poll_owner * exn * Printexc.raw_backtrace

let wrap callback argument =
  try callback argument with
  | Poll_failure _ as error -> raise_notrace error
  | error -> raise (Raised (error, Printexc.get_raw_backtrace ()))

let protect callback action =
  try action (wrap callback) with Raised (error, backtrace) -> Printexc.raise_with_backtrace error backtrace

let protect_option callback action =
  match callback with
  | None -> action None
  | Some callback -> protect callback (fun callback -> action (Some callback))

type scope = {wrap : 'a 'b. ('a -> 'b) -> 'a -> 'b}

let scoped action =
  let exception Scoped of exn * Printexc.raw_backtrace in
  let wrap callback argument =
    try callback argument with
    | Poll_failure _ as error -> raise_notrace error
    | error -> raise (Scoped (error, Printexc.get_raw_backtrace ())) in
  try action {wrap} with
  | Scoped (error, backtrace) -> Printexc.raise_with_backtrace error backtrace
