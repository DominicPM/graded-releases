(** A fault of a procedure is not a refusal, however its message reads: a
    handler of refusals does not take it for one, and its entry point reports
    it under the procedure's name. *)
open Graded
open Check

let () =
  run "an entry point refuses a fault under its own name" (fun () ->
      let refused action = match Replay_fault.confine ~procedure:"arith" action with
        | _ -> None | exception Refusal.Refused message -> Some message in
      check "its own fault is named once"
        (refused (fun () -> Replay_fault.fault ~source:"arith" "internal: %s" "forged") =
         Some "arith: internal: forged");
      check "a fault of a procedure it uses names both"
        (refused (fun () -> Replay_fault.fault ~source:"ring" "internal inference failed: %s" "x") =
         Some "arith: ring: internal inference failed: x");
      check "a refusal passes through unchanged"
        (match Replay_fault.confine ~procedure:"arith" (fun () -> Refusal.refuse "arith: no contradiction") with
         | _ -> false | exception Refusal.Refused message -> message = "arith: no contradiction");
      check "a fault is not caught as a refusal on its way"
        (match (try Replay_fault.fault ~source:"arith" "internal: %s" "x" with Refusal.Refused _ -> ()) with
         | () -> false | exception Replay_fault.Fault _ -> true))
