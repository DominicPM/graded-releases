[@@@warning "+4"]

(** Exceptions that carry control; see the interface. *)

exception Cancelled

type cause = Steps | Memory | Allowance

type limit = { cause : cause; message : string }

exception Resource_limit of limit

let limit ?(cause = Allowance) message = Resource_limit {cause; message}

let exceeded ?cause message = raise (limit ?cause message)

let extend limit text = {limit with message = limit.message ^ text}

let is_control = function
  | Cancelled | Resource_limit _ | Graded_trusted.Work_budget.Exhausted | Out_of_memory | Stack_overflow | Sys.Break
  | Callback_guard.Poll_failure _ -> true
  | _ -> false

type exhaustion = { code : string; message : string; transient : bool }

let exhaustion = function
  | Stack_overflow ->
      Some {code = "resource.stack_exhausted"; message = "the stack was exhausted: the input is nested too deeply";
            transient = false}
  | Out_of_memory ->
      Some {code = "resource.memory_exhausted";
            message = "the process could not allocate the memory this work needed, as when other work holds most of it";
            transient = true}
  | Resource_limit {message; _} -> Some {code = "request.resource_limit"; message; transient = false}
  | Graded_trusted.Work_budget.Exhausted ->
      Some {code = "request.resource_limit"; message = "the kernel work budget was exhausted"; transient = false}
  | _ -> None

(* Worker guards need only the policy, not a reporting record. In particular,
   dynamic resource-limit messages otherwise allocate a record and option on
   every classification while the worker is recovering from exhaustion. *)
let confined exn = not (is_control exn) || match exn with
  | Resource_limit _ | Graded_trusted.Work_budget.Exhausted | Out_of_memory | Stack_overflow -> true
  | _ -> false

let cleanup_first ~finally action =
  match action () with
  | value -> finally (); value
  | exception error ->
      finally ();
      let backtrace = Printexc.get_raw_backtrace () in
      Printexc.raise_with_backtrace error backtrace
