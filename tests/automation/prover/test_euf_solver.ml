(** Symbolic goals the extracted SMT engine cannot prove never become
    proofs: a candidate model, opaque propositional atoms and an equality
    that nothing decides at I are refused. The equality goals it proves are
    the congruence examples of Logic.SMT.EGraph.Examples. *)
open Graded
open Check

let bootstrap = Bootstrap.create ()
let theory = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class
    ~tuple:bootstrap.tuple bootstrap.state ~name:(Theory_name.of_string "EqualityGoals")
let () =
  run "unsupported models and arbitrary propositions never become proofs" (fun () ->
      let prove text = Proof_method.prove theory
          (Tactics.mk_goal ~bound:World.intuitionistic (Parser.parse_prop (Theory.syntax theory) text))
          (script "smt") in
      check "a native candidate model is a refusal" (match prove "(f : α → α) a = a" with
          | Error _ -> true | Ok _ -> false);
      check "opaque propositional atoms are refused" (match prove "p ⇒ q" with
          | Error _ -> true | Ok _ -> false);
      check "an arbitrary equality is not assumed decidable at I"
        (match prove "(x : α) = y ∨ x ≠ y" with Error _ -> true | Ok _ -> false));
  finish ()
