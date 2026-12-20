(** The [sep] rules: registration by shape, refusals where they are
    declared, and diagnostics for failed method calls. *)
open Check
open Separation_fixture

let () =
  run "a rule that concludes no entailment is refused where it is declared" (fun () ->
      fails_reporting "the shape is named" "sep: a rule concludes an entailment of a registered separation logic"
        (fun () -> checked "context ResourceLogic where\n  include Notation\n\n  declare pure_true [sep]\n\nend\n"));
  run "a rule whose atoms are only quantified variables is refused" (fun () ->
      fails_reporting "the shape is named" "a rule needs an atom, on one side or the other"
        (fun () -> checked "context ResourceLogic where\n  include Notation\n\n  declare subset_refl [sep]\n\nend\n"));
  run "a sep del: section must remove a rule" (fun () ->
      fails_reporting "the fact is named" "del: removed no rule; pure_frame_intro is not registered here"
        (fun () -> checked "context ResourceLogic where\n  include Notation\n\n  lemma unchanged:\n    shows P ⊢ P\n  by (auto sep del: pure_frame_intro)\n\nend\n"));
  run "a sep: section refuses a misshapen rule at the section" (fun () ->
      fails_reporting "the section is refused" "sep: a rule concludes an entailment"
        (fun () -> checked "context ResourceLogic where\n  include Notation\n\n  lemma unchanged:\n    shows P ⊢ P\n  by (auto sep: separating_commutative)\n\nend\n"));
  run "wp registration refuses a variable assertion"
    (fun () -> fails_reporting "the rejected goal shape is named" "constant-headed assertion"
        (fun () -> checked "context ResourceLogic where\n  declare subset_refl [wp]\nend\n"));
  run "a missing WP shape reports the program assertion" (fun () ->
      fails_reporting "missing wp" "no [wp] rule matches"
        (fun () -> checked {|def mark : set α → set α where
  mark P = P

context ResourceLogic where
  include Notation

  lemma double [wp]:
    shows P ⊢ mark (mark P)
  by (simp add: mark.def subset_refl)

  lemma missing_step:
    shows P ⋆ Q ⊢ mark (P ⋆ Q)
  by sep
end
|}));
  let contract_def = {|def contract : set α → set α where
  contract P = P

|} in
  run "an unguarded call cannot use a later recursive contract" (fun () ->
      fails_reporting "the later obligation is visible" "neither under the later modality nor closed"
        (fun () -> checked_indexed (contract_def ^ {|context StepIndexedLogic where
  include Notation

  lemma unguarded:
    assumes recursive: ▷P ⊢ contract Q
      shows P ⋆ S ⊢ contract Q ⋆ S
  by (sep spec: recursive)
end
|})));
  run "a contract cannot create a missing resource" (fun () ->
      fails_reporting "the owed assertion is visible" "cannot cancel the goal atom"
        (fun () -> checked (contract_def ^ {|context ResourceLogic where
  include Notation

  lemma missing:
    assumes advertised: R ⊢ contract Q
      shows P ⋆ S ⊢ contract Q ⋆ S
  by (sep spec: advertised)
end
|})));
  finish ()
