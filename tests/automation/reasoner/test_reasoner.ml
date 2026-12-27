(* The classical reasoner: the ladder, and what it records in the grade. *)

open Graded
open Kernel
open Tactics
open Check

module Fixture = Fixture.Make (struct let theories = ["Function.Basic"; "Sets.Set.Basic"] end)
open Fixture

let set_scope = Namespace.open_namespace (Ident.of_string "Sets.Set.Basic") Namespace.empty

let prop s = Parser.parse_prop ~scope:set_scope (Environment.syntax environment) s
let classical = World.classical

(* The ruleset the headline group uses: the default one, and case analysis on
   an arbitrary proposition, which is the only classical thing in it. *)
let with_lem = Rules.add_splits (Environment.snapshot environment).reasoner [ Rules.lem_split ]

let () =
  run "direct search checks cancellation before building its ruleset" (fun () ->
      let p = make_variable ("p", prop_type) in
      let goal = mk_goal ~bound:World.intuitionistic ~ctx:[p] p in
      let x = make_variable ("x", alpha_type) in
      let rule = Logic.generalise x (Conversion.reflexive x) in
      let supplied = List.init 1_000 (fun _ -> rule) in
      let cancelled name tactic =
        let requested = ref false in
        let request = Search_control.start {Search_control.default with cancelled = (fun () -> !requested)} in
        requested := true;
        Gc.full_major ();
        let before = Gc.allocated_bytes () in
        let result = match tactic request supplied goal with
          | exception Search_control.Cancelled -> true
          | _ | exception Refusal.Refused _ -> false in
        let allocated = Gc.allocated_bytes () -. before in
        check (Printf.sprintf "%s without building the ruleset (%.0f bytes)" name allocated)
          (result && allocated < 1_000_000.) in
      cancelled "fast checks cancellation first" (fun control facts goal -> Reasoner.fast ~control facts goal);
      cancelled "best checks cancellation first" (fun control facts goal -> Reasoner.best ~control facts goal);
      let during name tactic =
        let polls = ref 0 in
        let request = Search_control.start {Search_control.default with cancelled = (fun () -> incr polls; !polls >= 3)} in
        Gc.full_major ();
        let before = Gc.allocated_bytes () in
        let result = match tactic request supplied goal with
          | exception Search_control.Cancelled -> true
          | _ | exception Refusal.Refused _ -> false in
        let allocated = Gc.allocated_bytes () -. before in
        check (Printf.sprintf "%s interrupts ruleset construction (%.0f bytes)" name allocated)
          (result && allocated < 8_000_000.) in
      during "fast" (fun control facts goal -> Reasoner.fast ~control facts goal);
      during "best" (fun control facts goal -> Reasoner.best ~control facts goal));
  run "direct reasoners observe cancellation during arithmetic work" (fun () ->
      let p = make_variable ("p", prop_type) in
      let goal = mk_goal ~bound:World.intuitionistic ~ctx:[p] p in
      let test name make =
        let cancelled = ref false and completed = ref false in
        let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
        let arith _ _ =
          cancelled := true;
          for _ = 1 to 200 do Work_budget.step () done;
          completed := true;
          failwith "no arithmetic proof" in
        let outcome = match make ~control ~arith [] goal with
          | exception Search_control.Cancelled -> true
          | _ | exception Refusal.Refused _ -> false in
        check (Printf.sprintf "%s interrupts arithmetic work (cancelled=%b completed=%b)" name outcome !completed)
          (outcome && not !completed) in
      test "auto" (fun ~control ~arith ths goal -> Reasoner.auto ~depth:0 ~control ~arith ths goal);
      test "force" (fun ~control ~arith ths goal -> Reasoner.force ~depth:0 ~control ~arith ths goal));
  run "auto passes over a simp rule beyond the bound" (fun () ->
      (* [⊢ (q ∧ ⊤) = q] lifted to [C], tried before the basic rewrite that
         proves the same at [I]: the simplification inside auto must use
         the latter, and only it reaches [P q] from [P (q ∧ ⊤)]. *)
      let classical_rule = lift classical (Simp.simp_conversion Simp.basic_ss (prop "(q:prop) ∧ ⊤")) in
      let ss = Simp.addsimps Simp.basic_ss [ classical_rule ] in
      let lines = ref [] in
      let control = Search_control.start
          { Search_control.default with trace = Some (fun event -> lines := event.Search_control.message :: !lines) } in
      let assumption = Conversion.assumption (prop "(P:prop → prop) q") in
      let goal = { (mk_goal ~bound:World.intuitionistic (prop "(P:prop → prop) (q ∧ ⊤)")) with asl = [ ("h", assumption) ] } in
      (match Reasoner.auto ~ss ~control [] goal with
       | [], just -> check "auto closes the goal constructively" (is_constructive (just []))
       | _ -> check "auto closes the goal" false);
      check "the trace says the classical rule was skipped for grade"
        (List.exists (fun line -> contains line "skipped for grade") !lines));
  run "force says when only a fact beyond the bound would do" (fun () ->
      (* Excluded middle, supplied as a fact, proves [q ∨ ¬q] at once, but
         at [C].  Under [I] every engine fails; the intuitionistic prover's
         refusal for grade is the answer, not the last engine's. *)
      let p = make_variable ("p", prop_type) in
      let excluded_middle = Logic.generalise p (Schemas.lem p) in
      refused_with "the refusal for grade is kept"
        "force: iprover: grade C exceeds the goal's grade I" (fun () ->
          prove ~bound:World.intuitionistic (prop "(q:prop) ∨ ¬q") (Reasoner.force [ excluded_middle ]));
      check "and it is still a refusal for grade, not one of an inapplicable method"
        (match prove ~bound:World.intuitionistic (prop "(q:prop) ∨ ¬q") (Reasoner.force [ excluded_middle ]) with
         | _ -> false
         | exception Refusal.Refused {origin = Refusal.Grade_exceeded; _} -> true
         | exception Refusal.Refused _ -> false));
  run "the safe steps" (fun () ->
      let both = mk_goal ~bound:World.intuitionistic (prop "(p:prop) ∧ q") in
      check "safe splits a conjunctive goal" (List.length (fst (Reasoner.safe [] both)) = 2);
      refused_with "where clarify will not, having nothing to do that leaves one goal" "clarify: no step applies" (fun () ->
          Reasoner.clarify [] both);
      check "both take a goal's quantifiers and implications apart, which here settles it"
        (List.is_empty (fst (Reasoner.clarify [] (mk_goal ~bound:World.intuitionistic (prop "∀x:α. P x ⇒ P x"))))));
  run "unique existence assumptions expose both clauses" (fun () ->
      refused_with "unique existence cannot invent an element of an unrelated type" "force: no proof found" (fun () ->
          prove ~bound:World.intuitionistic (prop "(∃!p:prop. p = ⊤) ⇒ (∃x:α. x = x)")
            (Reasoner.force [])));
  run "function extensionality is safe automation" (fun () ->
      refused_with "extensionality cannot manufacture pointwise equality" "proof: unsolved goals" (fun () ->
          prove ~bound:World.intuitionistic (prop "∀f g:α → β. f = g") (Reasoner.auto [])));
  run "elimination rules settle their other premises from the assumptions" (fun () ->
      (* An obtains rule for a limit: the major premise fixes the sequence and
         its limit, and only the side condition fixes the tolerance. *)
      let definition = Definition.define environment (Parser.parse_definition (Environment.syntax environment)
          "def limit_of : (nat → nat) → nat → prop where limit_of s l = (∀e. ¬(e = l) ⇒ (∃N. s N = e))") in
      let rule = prove ~bound:World.intuitionistic
          (prop "∀s l e q. limit_of s l ⇒ ¬(e = l) ⇒ (∀N:nat. s N = e ⇒ q) ⇒ q")
          (Reasoner.force ~ss:(Simp.addsimps Simp.basic_ss [ definition ]) []) in
      let rs = Rules.add_elims ~strict:true Rules.empty_rs [ rule ] in
      let theorem = prove ~bound:World.intuitionistic (prop "∀s l h. limit_of s l ⇒ ¬(h = l) ⇒ ∃M:nat. s M = h") (Reasoner.auto ~rs []) in
      check "auto eliminates with the rule and witnesses the obtained parameter" (closed_constructive theorem);
      refused_with "a side condition no assumption settles leaves the rule unused" "proof: unsolved goals" (fun () ->
          prove ~bound:World.intuitionistic (prop "∀s l h. limit_of s l ⇒ ∃M:nat. s M = h") (Reasoner.auto ~rs [])));
  run "introduction rules expose computation during search" (fun () ->
      let rs = Rules.add_intros Rules.empty_rs [fact "Function.Basic.injective_intro"] in
      let ss = Simp.addsimps Simp.empty_ss [fact "Function.Basic.identity_apply"] in
      let statement = prop "Function.Basic.injective Function.Basic.identity" in
      List.iter (fun (name, tactic) ->
          let theorem = prove ~bound:World.intuitionistic statement tactic in
          check (name ^ " reconstructs the proof without unfolding injectivity")
            (is_constructive theorem && List.is_empty (hypotheses theorem) && List.is_empty (context theorem)))
        ["auto", Reasoner.auto ~rs ~ss []; "force", Reasoner.force ~rs ~ss []];
      refused_with "the introduction rule does not prove arbitrary functions injective" "proof: unsolved goals" (fun () ->
          prove ~bound:World.intuitionistic (prop "∀f:α → β. Function.Basic.injective f")
            (Reasoner.auto ~rs ~ss [])));
  run "search" (fun () ->
      refused_with "a search too shallow gives up" "fast: no proof found" (fun () ->
          prove ~bound:World.intuitionistic (prop "∀p q. p ⇒ (p ∨ q) ∨ q") (Reasoner.fast ~depth:0 []));
      check "and a deeper one succeeds"
        (is_constructive
           (prove ~bound:World.intuitionistic (prop "∀p q. p ⇒ (p ∨ q) ∨ q") (Reasoner.fast ~depth:2 []))));
  run "the grade records the reasoning" (fun () ->
      (* One family of tactics, and the same ruleset throughout: what the
         grade says is decided by the steps the proof actually took. *)
      check "a classical rule proves a classical theorem, at C"
        (at World.classical
           (prove ~bound:classical (prop "∀p q. ((p ⇒ q) ⇒ p) ⇒ p") (Reasoner.force ~rs:with_lem [])));
      check "the same ruleset proves an intuitionistic theorem at I"
        (is_constructive
           (prove ~bound:World.intuitionistic
              (prop "(∀x:α. P x ⇒ Q x) ⇒ (∃x. P x) ⇒ (∃x. Q x)")
              (Reasoner.force ~rs:with_lem [])));
      refused_with "and under a constructive bound the classical rule is never reached" "force: no proof found" (fun () ->
          prove ~bound:World.intuitionistic (prop "∀p q. ((p ⇒ q) ⇒ p) ⇒ p") (Reasoner.force ~rs:with_lem []));
      check "a negated goal asks for nothing classical"
        (is_constructive (prove ~bound:World.intuitionistic (prop "∀p. ¬(p ∧ ¬p)") (Reasoner.force ~rs:with_lem []))));
  run "an intuitionistic search that finds nothing does not end the request" (fun () ->
      (* The universal concludes the goal at three facts, each assumed twice
         over, so the intuitionistic search the simplifier and the ladder
         try on it has no proof and a great deal to try: more steps than the
         request has.  The classical search proves it at once, and is
         reached once the intuitionistic one has spent what a search tried
         beside others is allowed. *)
      let facts = String.concat " ⇒ " (List.concat_map (fun x -> [ "P " ^ x; "P " ^ x ]) [ "a"; "b"; "c" ]) in
      let goal =
        prop ("∀(P:α → prop) (R:α → α → α → prop) (G:α → prop) (q:prop) a b c. (∀x y z. P x ⇒ P y ⇒ P z ⇒ R x y z ⇒ G x) ⇒ "
              ^ facts ^ " ⇒ ((G a ⇒ q) ⇒ G a) ⇒ G a") in
      let proves name tactic =
        let control = Search_control.start { Search_control.default with max_steps = 30_000 } in
        let proved =
          try at World.classical (prove ~bound:classical goal (tactic control))
          with Search_control.Resource_limit _ | Refusal.Refused _ -> false in
        check (Printf.sprintf "%s: %d search steps" name (Search_control.used control)) proved in
      proves "force" (fun control -> Reasoner.force ~control ~rs:with_lem []);
      proves "auto" (fun control -> Reasoner.auto ~control ~rs:with_lem []));
  run "auto need not finish" (fun () ->
      let mixed = mk_goal ~bound:World.intuitionistic (prop "(p:prop) ∧ (q ⇒ q)") in
      check "it closes what it can and leaves the rest"
        (match fst (Reasoner.auto [] mixed) with [ g ] -> alpha_equal g.w pv | _ -> false);
      refused_with "so a proof through auto alone is unfinished" "proof: unsolved goals" (fun () ->
          prove ~bound:World.intuitionistic (prop "∀p. p ∧ (p ⇒ p)") (Reasoner.auto []));
      check "where a goal it can finish it does finish"
        (is_constructive (prove ~bound:World.intuitionistic (prop "∀p q. p ⇒ p ∧ (q ⇒ q)") (Reasoner.auto [])));
      refused_with "and on a goal it cannot touch it stops rather than going on for ever" "proof: unsolved goals" (fun () ->
          prove ~bound:World.intuitionistic (prop "∀p q. p ⇒ q") (Reasoner.auto [])));
  run "an elimination is offered once for each assumption it takes apart" (fun () ->
      (* Each member of the union lies in [insert b N] by its own inclusion,
         taken apart by [subset_dest].  Offered only on the first inclusion,
         the rule reached the third by spending a guess on each before it,
         and auto's three guesses ran out: introducing the inclusion and
         instantiating the member's take one each. *)
      let snapshot = Environment.snapshot environment in
      let goal = mk_goal ~bound:World.intuitionistic (prop "(A:set α) ⊆ insert b N ⇒ (B:set α) ⊆ insert b N ⇒ x ∈ B") in
      let after = fst (Reasoner.clarify [] goal) in
      (match after with
       | [ g ] ->
           check "a rule applies to either inclusion"
             (List.exists (fun r -> List.length (Rules.elim_alternatives r g) = 2) (Rules.elim_candidates snapshot.reasoner g))
       | _ -> check "clarify leaves one goal" false));
  run "best-first limits count expanded states" (fun () ->
      let limits = {Reasoner.default_limits with search_nodes = 1} in
      check "one expansion can close a goal" (is_constructive
          (prove ~bound:World.intuitionistic Syntax.truth_term (Reasoner.best ~limits []))));
  run "declared safe cycles are bounded on every entry point" (fun () ->
      let define text = Environment.declare environment (fun signature ->
          new_basic_definition signature (Parser.parse_term ~scope:set_scope (Environment.syntax environment) text)) in
      let f = define "cycle_f = \\(x:prop). x" in
      let g = define "cycle_g = \\(x:prop). x" in
      let x = make_variable ("x", prop_type) in
      let equation = transitivity (Conversion.beta_rule (Conversion.apply_to_theorem f x)) (Conversion.sym (Conversion.beta_rule (Conversion.apply_to_theorem g x))) in
      let forward, backward = Logic.equality_implication_rule equation in
      let rs = Rules.add_intros ~safe:true Rules.empty_rs [Logic.generalise x forward; Logic.generalise x backward] in
      let limits = {Reasoner.safe_steps = 3; search_nodes = 3; stated = []} in
      let goal = mk_goal ~bound:World.intuitionistic (prop "cycle_f ⊤") in
      (* Each gives up at its own limit, naming it, and an alternative is
         then tried; force has tried every engine it has by then. *)
      List.iter (fun (name, tactic, message) ->
          refused_with (name ^ " gives up at its limit") message (fun () -> tactic goal);
          let fallback = ref false in
          ignore (orelse tactic (fun goal -> fallback := true; all_tac goal) goal);
          check (name ^ " leaves the goal to an alternative") !fallback)
        ["safe", Reasoner.safe ~rs ~limits [], "safe: too many safe steps in a row";
         "clarify", Reasoner.clarify ~rs ~limits [], "clarify: too many safe steps in a row";
         "clarsimp", Reasoner.clarsimp ~rs ~limits [], "clarsimp: too many safe steps in a row";
         "force", Reasoner.force ~rs ~limits [], "force: no proof found";
         "fast", Reasoner.fast ~rs ~limits [], "fast: too many safe steps in a row";
         "best", Reasoner.best ~rs ~limits [], "best: node limit of 3 reached"];
      check "auto leaves the goal it could not close"
        (match Reasoner.auto ~rs ~limits [] goal with
         | [ left ], _ -> alpha_equal left.w goal.w
         | _ -> false));
  run "force goes on to the next engine when best-first search gives up" (fun () ->
      (* Peirce's law: no search here closes it without classical case
         analysis, so best-first search runs into its node limit and only
         the classical tableau, after it, finds the proof. *)
      let peirce = prop "((p ⇒ q) ⇒ p) ⇒ p" in
      let limits = {Reasoner.default_limits with search_nodes = 2} in
      refused_with "best-first search gives up at its limit" "best: node limit of 2 reached"
        (fun () -> Reasoner.best ~limits [] (mk_goal ~bound:classical peirce));
      check "force proves it with the tableau after that"
        (World.equal (grade (prove ~bound:classical peirce (Reasoner.force ~limits []))) classical));
  run "a search may rest only on the goal's assumptions" (fun () ->
      let goal = prop "(P:α → prop) a" in
      refused_with "a supplied rule with a hypothesis of its own is refused"
        "fast: the proof rests on an assumption the goal does not make"
        (fun () -> Reasoner.fast [ Conversion.assumption goal ] (mk_goal ~bound:World.intuitionistic goal)));
  run "a step that is the only one possible is not a guess" (fun () ->
      (* Introduction rules each concluding about one constructor build a
         well-formed term in as many steps as it has constructors, each the
         only step that applies but for taking a variable apart.  None is a
         guess, so auto's depth of three guesses does not bound the depth of
         the term. *)
      let control = Search_control.start { Search_control.default with max_steps = 200_000 } in
      check_ok "a term five constructors deep" (check_document ~control theory {|theory Formed where
data expression = Leaf | Plus expression expression | Times expression expression | Next expression
def formed : expression → prop where
  formed e = ⊤
lemma formed_leaf [simp]:
  shows formed Leaf
by (simp add: formed.def)
lemma formed_plus [intro]:
  assumes formed left
      and formed right
    shows formed (Plus left right)
by (simp add: formed.def)
lemma formed_times [intro]:
  assumes formed left
      and formed right
    shows formed (Times left right)
by (simp add: formed.def)
lemma formed_next [intro]:
  assumes formed argument
    shows formed (Next argument)
by (simp add: formed.def)
lemma deep:
  shows formed (Plus (Times (Plus Leaf (Next Leaf)) (Next (Plus (Times Leaf Leaf) Leaf))) (Next (Next (Plus Leaf Leaf))))
by (auto intro: formed_plus formed_times formed_next)
lemma deep_over_variables:
    fixes x y : expression
  assumes formed x
      and formed y
    shows formed (Plus (Times (Plus x (Next y)) (Next (Plus (Times x y) x))) (Next (Next (Plus y x))))
using assms
by (auto intro: formed_plus formed_times formed_next)
|}));
  finish ()
