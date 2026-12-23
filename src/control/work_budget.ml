[@@@warning "+4"]

(** Trusted cooperative counters with an untrusted poll-callback boundary. *)

include Graded_trusted.Work_budget

(* The leave callbacks of the scopes open on this domain, innermost first. *)
let leaving = Domain.DLS.new_key (fun () -> [])

(* The scope's callback is installed for the action alone, and restored, as
   other domain-local scopes are, before an exception's backtrace is copied. *)
let with_leave leave action =
  let outer = Domain.DLS.get leaving in
  let installed = leave :: outer in
  match Domain.DLS.set leaving installed; action () with
  | value -> Domain.DLS.set leaving outer; value
  | exception error -> Domain.DLS.set leaving outer; raise error

let uncharged action =
  let value = Graded_trusted.Work_budget.uncharged action in
  List.iter (fun leave -> leave ()) (Domain.DLS.get leaving);
  value

let with_limit ~steps ?poll_every ?observe ?leave ~poll action =
  let owner = Callback_guard.poll_owner () in
  let guarded poll () =
    try poll () with
    | Callback_guard.Poll_failure _ as error -> raise_notrace error
    | error when Control_exception.is_control error -> raise_notrace error
    | error -> raise (Callback_guard.Poll_failure (owner, error, Printexc.get_raw_backtrace ())) in
  let action = match leave with
    | None -> action
    | Some leave -> let leave = guarded leave in fun () -> with_leave leave action in
  try Graded_trusted.Work_budget.with_limit ~steps ?poll_every ?observe:(Option.map guarded observe)
        ~poll:(guarded poll) action with
  | Callback_guard.Poll_failure (actual, error, backtrace) when actual == owner ->
      Printexc.raise_with_backtrace error backtrace
