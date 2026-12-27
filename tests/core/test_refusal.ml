(* Refusals carry their origin. *)

open Graded
open Check

let origin action =
  match action () with
  | _ -> None
  | exception Refusal.Refused {origin; reason} -> Some (origin, reason)

let () =
  run "a refusal says where it comes from" (fun () ->
      check "an ordinary refusal is of an inapplicable method"
        (origin (fun () -> Refusal.refuse "m: no") = Some (Refusal.Not_applicable, "m: no"));
      check "a restated refusal keeps the origin it is given"
        (origin (fun () -> Refusal.refuse_as Refusal.Grade_exceeded "m: grade C")
         = Some (Refusal.Grade_exceeded, "m: grade C"));
      check "the kernel refuses with its own origin"
        (match origin (fun () -> Kernel.transitivity (Kernel.reflexivity Syntax.truth_term)
                                   (Kernel.reflexivity Syntax.falsity_term)) with
         | Some (Refusal.Kernel_condition, _) -> true
         | Some _ | None -> false));
  finish ()
