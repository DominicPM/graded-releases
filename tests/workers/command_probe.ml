(** Deliberate faults at the command-line tools' error boundary,
    {!Runtime_options.main}, injected only in this test executable. Usage:
    [command_probe violated|cancelled|interrupted|exhausted|refused]: the run
    breaks an internal invariant, is cancelled or interrupted, exhausts its
    budget, or refuses its input. *)
open Graded

let () =
  Runtime_options.main ~program:"command_probe" ~workload:Checking ~usage:"command_probe violated|cancelled|interrupted|exhausted|refused" (fun () ->
      match Sys.argv with
      | [|_; "violated"|] -> Internal_error.violated "an injected fault"
      | [|_; "cancelled"|] -> raise Control_exception.Cancelled
      | [|_; "interrupted"|] -> raise Sys.Break
      | [|_; "exhausted"|] -> raise (Control_exception.Resource_limit "the injected budget is exhausted")
      | [|_; "refused"|] -> failwith "An injected refusal."
      | _ -> raise (Runtime_options.Usage "expected violated, cancelled, interrupted, exhausted or refused"))
