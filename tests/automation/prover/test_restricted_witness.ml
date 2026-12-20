(** A witness chosen under a smaller domain.  From [∀x. A x ⇒ ∃r. P r ∧ ∀y.
    A y ⇒ Q x y r] and [∀x. B x ⇒ A x] follows the same statement about
    [B]: the assumed existential is eliminated at [x] to a fresh [r], which
    is the goal's witness, and the universal it leaves is discharged by
    chaining through [B ⊆ A].  It is the shape of restricting a continuous
    function to a subset, and [blast] and [auto] prove it in few steps. *)
open Graded
open Check

let bootstrap = Bootstrap.create ()

let foundation = Foundation.create bootstrap

let initial = Theory.import ~name:(Theory_name.of_string "RestrictedWitness") foundation []

(* The goal with the assumptions as premises, under a step budget: a
   search that only finds the proof after exploring the universals of the
   context in every order fails here rather than running on. *)
let premise =
  "(∀x:α. A x ⇒ (∃r:β. P r ∧ (∀y. A y ⇒ Q x y r))) ⇒ (∀x. B x ⇒ A x) \
   ⇒ ∀x. B x ⇒ (∃r. P r ∧ (∀y. B y ⇒ Q x y r))"

let goal text = Tactics.mk_goal ~bound:World.intuitionistic (Statement.conclusion (Theory.parse_statement initial text))

let () =
  List.iter (fun method_ ->
      run ("a witness for a restricted domain is found within a small budget by " ^ method_) (fun () ->
          let control = Search_control.start { Search_control.default with max_steps = 30_000 } in
          check_ok method_ (Proof_method.prove ~control initial (goal premise) (script method_))))
    ["blast"; "auto"];
  finish ()
