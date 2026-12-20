(** A cited fact whose antecedent is existential is a rule like any other.
    [∀x. (∃s. P s ∧ R x s) ⇒ C x] says what [∀x s. P s ∧ R x s ⇒ C x]
    says, and it is in that form that the facts [P s] and [R x s] settle
    its instance by unification; its conclusion, a disjunction, is then
    taken apart for the goal's disjuncts.  It is the shape [simp add:
    subset.def] leaves of a hypothesis [⋃ A ⊆ ⋃ B ∪ G], and Isabelle's
    [auto] and [blast] prove such a goal at once. *)
open Graded
open Check

let bootstrap = Bootstrap.create ()

let foundation = Foundation.create bootstrap

let initial = Theory.import ~name:(Theory_name.of_string "ExistentialAntecedent") foundation []

(* The goal with the fact as its premise, stated for a constructive
   bound: [blast]'s refutation is classical, so it hands the search to
   [iprover], which must find the proof in a handful of choices too. *)
let premise =
  "(∀x:α. (∃s:β. P s ∧ R x s) ⇒ (∃s:β. Q s ∧ B x s) ∨ A x) \
   ⇒ ∀x. E x ∨ (∃s. P s ∧ R x s) ⇒ (E x ∨ (∃s. Q s ∧ B x s)) ∨ A x"

let goal text = Tactics.mk_goal ~bound:World.intuitionistic (Statement.conclusion (Theory.parse_statement initial text))

let () =
  List.iter (fun method_ ->
      run ("an existential antecedent is instantiated from the facts within a small budget by " ^ method_) (fun () ->
          let control = Search_control.start { Search_control.default with max_steps = 2_000 } in
          check_ok method_ (Proof_method.prove ~control initial (goal premise) (script method_))))
    ["blast"; "iprover"; "auto"];
  finish ()
