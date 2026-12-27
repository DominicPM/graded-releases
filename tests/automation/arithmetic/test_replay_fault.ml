(** A fault of a procedure is not a refusal, however its message reads: a
    handler of refusals does not take it for one, and its entry point refuses
    it as a fault under the procedure's name. A stale export passes the
    procedure's handlers in the same way, and its entry point refuses it as
    an ordinary refusal of the goal. *)
open Graded
open Check

let () =
  run "an entry point refuses a fault under its own name" (fun () ->
      let refused action = match Replay_fault.confine ~procedure:"arith" action with
        | _ -> None | exception Refusal.Refused {origin = Refusal.Fault; reason} -> Some reason in
      check "its own fault is named once"
        (refused (fun () -> Replay_fault.fault ~source:"arith" "internal: %s" "forged") =
         Some "arith: internal: forged");
      check "a fault of a procedure it uses names both"
        (refused (fun () -> Replay_fault.fault ~source:"ring" "internal inference failed: %s" "x") =
         Some "arith: ring: internal inference failed: x");
      check "a stale export is refused as an ordinary refusal of the goal, not as a fault"
        (match Replay_fault.confine ~procedure:"arith" (fun () -> Replay_fault.stale ~source:"arith" "regenerate it") with
         | _ -> false
         | exception Refusal.Refused {origin = Refusal.Not_applicable; reason} -> reason = "arith: regenerate it");
      check "a refusal passes through unchanged"
        (match Replay_fault.confine ~procedure:"arith" (fun () -> Refusal.refuse "arith: no contradiction") with
         | _ -> false
         | exception Refusal.Refused {origin = Refusal.Not_applicable; reason} -> reason = "arith: no contradiction");
      check "and so does a kernel rejection"
        (match Replay_fault.confine ~procedure:"arith" (fun () ->
             Kernel.transitivity (Kernel.reflexivity Syntax.truth_term) (Kernel.reflexivity Syntax.falsity_term)) with
         | _ -> false | exception Refusal.Refused {origin = Refusal.Kernel_condition; _} -> true);
      check "a fault is not caught as a refusal on its way"
        (match (try Replay_fault.fault ~source:"arith" "internal: %s" "x" with Refusal.Refused _ -> ()) with
         | () -> false | exception Replay_fault.Fault _ -> true);
      check "nor is a stale export"
        (match (try Replay_fault.stale ~source:"arith" "x" with Refusal.Refused _ -> ()) with
         | () -> false | exception Replay_fault.Stale _ -> true));
  finish ()
