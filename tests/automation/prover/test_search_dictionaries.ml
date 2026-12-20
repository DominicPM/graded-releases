(** Formula search must settle class binders before syntactic unification:
    the canonical projection out of a diamond may bypass the class in a
    supplied rule. The tiny hierarchy reproduces the complete-field/order
    case without loading that library. *)
open Graded
open Check

module Natural_fixture = Fixture.Make (struct let theories =
  ["Arithmetic.Natural.Addition"; "Arithmetic.Natural.Basic";
   "Arithmetic.Natural.Comparison"; "Order.Linear"] end)

module Fixture = Fixture.Make (struct let theories = [] end)

let preamble = {|class RelationOps α where
  weak : α → α → prop,
  strict : α → α → prop
class RelationOps α ⇒ Related α where
  satisfying opposite: ¬weak x y ⇔ strict y x
class (RelationOps α, Related α) ⇒ StrongRelated α where
lemma opposite:
  fixes α : {Related}
    and x y : α
  shows ¬weak x y ⇔ strict y x
by (rule Related.opposite)
|}

let initial = Theory.import ~name:(Theory_name.of_string "SearchDictionaries") Fixture.theory []

let checked body = check_theory initial "SearchDictionaries" (preamble ^ body)

(* The simple arithmetic chain needs a goal-directed partial instance of
   transitivity before the supplied universal bound connects to the goal.
   No A64 syntax, new axioms, or witness of an arbitrary type is required. *)
let natural_initial = Theory.import ~name:(Theory_name.of_string "SearchNaturalBounds") Natural_fixture.theory []

let natural_bounds = {|open Arithmetic.Natural.Addition
open Arithmetic.Natural.Basic
open Arithmetic.Natural.Comparison
open Order.Linear
type bounded = {n : ℕ | n < 1} via number
lemma bound:
  fixes r : bounded
  shows number r < 1
proof -
  have represented: ∃s : bounded. number s = number r
    by (witness r) auto
  show ?thesis
    using bounded.range[of (number r)] represented
    by auto
qed
lemma next_bound:
  fixes r : bounded
  shows number r < 2
proof -
  have successor: (1 : ℕ) < 2
    by simp
  show ?thesis
    by (iprover only: less_trans bound successor)
qed
|}

let () =
  run "dictionary binder discovery charges shared goal traversal" (fun () ->
      let shared = List.fold_left (fun term _ -> Syntax.make_conjunction (term, term))
          Syntax.truth_term (List.init 12 Fun.id) in
      let goal = Tactics.mk_goal ~bound:World.intuitionistic shared in
      let unclassed = Search_control.start {Search_control.default with max_steps = 1} in
      ignore (Search.canonical_forms ~control:unclassed Dictionary_matching.no_dictionaries [] goal);
      check "without a recorded class the goal is not traversed and nothing is charged"
        (Search_control.used unclassed = 0);
      let document = success (checked "") in
      let dictionaries = Simp.dictionaries (Theory.environment document.Theory_document.theory).simplifier in
      check "the class hierarchy records classes" (Dictionary_matching.has_classes dictionaries);
      let control = Search_control.start {Search_control.default with max_steps = 256} in
      ignore (Search.canonical_forms ~control dictionaries [] goal);
      check "shared nodes are charged once instead of expanded as a tree"
        (Search_control.used control > 0 && Search_control.used control < 256);
      let stopped = Search_control.start {Search_control.default with max_steps = 1} in
      check "a small search budget stops binder discovery"
        (match Search.canonical_forms ~control:stopped dictionaries [] goal with
         | exception Search_control.Resource_limit _ -> true
         | _ -> false));
  run "a goal carrying no dictionary settles no rule's dictionaries" (fun () ->
      (* The goal's dictionaries are read once for every rule: a theory
         whose rules quantify class dictionaries costs a goal without one
         nothing per rule. *)
      let theory = (success (checked "")).Theory_document.theory in
      let rule = List.hd (Theory.fact theory (Ident.of_string "opposite")).theorems in
      let dictionaries = Rules.dictionaries (Theory.environment theory).Environment.reasoner in
      let p = Kernel.make_variable ("p", Kernel.prop_type) in
      let goal = Tactics.mk_goal ~bound:World.intuitionistic
          (List.fold_left (fun term _ -> Syntax.make_conjunction (term, p)) p (List.init 16 Fun.id)) in
      let used rules =
        let control = Search_control.start Search_control.default in
        ignore (Search.canonical_forms ~control dictionaries rules goal);
        Search_control.used control in
      let one = used [ rule ] in
      check "a rule quantifying a dictionary has the goal's dictionaries read" (one > used []);
      check "sixty-four rules cost a goal without dictionaries what one does"
        (used (List.init 64 (fun _ -> rule)) = one));
  run "a generic bound and generic transitivity settle jointly" (fun () ->
      let result, used = work (fun () -> check_theory natural_initial "SearchNaturalBounds" natural_bounds) in
      let document = success result in
      let theorem = List.hd (Theory.fact document.Theory_document.theory
          (Ident.of_string "SearchNaturalBounds.next_bound")).theorems in
      check "the supplied universal bound gives a closed constructive theorem"
        (is_constructive theorem && List.is_empty (Kernel.hypotheses theorem) && List.is_empty (Kernel.context theorem));
      check (Printf.sprintf "the small chain remains bounded: %d kernel steps" used) (used < 1_000_000));
  run "dictionary specialisation cannot equate unrelated carriers" (fun () ->
      (* Use the same shallow search for both goals. It must find
         the contradiction on one carrier before we test two carriers. *)
      let solve strict = checked (Printf.sprintf {|
lemma carrier:
    fixes α : {StrongRelated}
      and β : {StrongRelated}
      and a b : α
      and c d : β
  assumes weak a b and %s
    shows ⊥
using assms
by (iprover (depth 4) add: opposite)
|} strict) in
      check_ok "the two laws contradict each other on one carrier" (solve "strict b a");
      rejected "different carriers" ~code:"proof.failed" ~message:"iprover: no proof found" (solve "strict d c"));
  run "an explicitly specialised dictionary stays rigid" (fun () ->
      let theory = (success (checked "")).Theory_document.theory in
      let rule = List.hd (Theory.fact theory (Ident.of_string "opposite")).theorems in
      let binders, _ = Syntax.strip_forall (Kernel.conclusion rule) in
      let dictionary = List.hd binders in
      let d1 = Kernel.make_variable ("d1", Kernel.type_of dictionary)
      and d2 = Kernel.make_variable ("d2", Kernel.type_of dictionary) in
      let variables, at_d2 = Logic.specialise_all_variables [] (Logic.specialise d2 rule) in
      let opposite = Kernel.conclusion at_d2 in
      let weak = Syntax.destruct_negation (Syntax.left_side opposite) and strict = Syntax.right_side opposite in
      let goal = Syntax.make_implication (weak, Syntax.make_implication (strict, Syntax.falsity_term)) in
      let dictionaries = Rules.dictionaries (Theory.environment theory).Environment.reasoner in
      refused_with "a rule fixed at d1 cannot contradict relations at d2" "iprover: no proof found"
        (fun () -> Tactics.prove ~bound:World.intuitionistic ~ctx:(d1 :: d2 :: variables) goal
            (Iprover.iprover ~depth:3 ~dictionaries [Logic.specialise d1 rule])));
  finish ()
