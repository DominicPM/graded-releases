(** Diagnostics for separation goals that cannot be discharged. *)
open Check
open Separation_fixture

(* Lemmas in the logic's context, after the registration. *)
let context body = "context ResourceLogic where\n  include Notation\n\n" ^ body ^ "\nend\n"

let () =
  run "a goal atom nothing cancels is reported with the candidates" (fun () ->
      fails_reporting "the atom and the rule's failure are named"
        "cannot cancel the goal atom R: it matches no atom of the hypothesis Q"
        (fun () -> checked (context "  lemma unmatched:\n    shows P ⋆ Q ⊢ P ⋆ R\n  by sep\n")));
  run "a rule whose side condition fails is named in the report" (fun () ->
      fails_reporting "the side condition is named" "its side condition P = emp is not discharged"
        (fun () -> checked (context
          "  def twice : set α → set α where\n    twice P = P ⋆ P\n\n  lemma guarded [sep]:\n    assumes P = emp\n      shows twice P ⊢ P ⋆ P\n  using assms\n  by (simp add: twice.def subset_refl)\n\n  lemma unguarded:\n    shows twice P ⊢ P ⋆ P\n  by sep\n")));
  finish ()
