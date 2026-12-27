(* Goal-directed proof: tactics, rewriting, and grade bounds on goals. *)

open Graded
open Kernel
open Syntax
open Tactics
open Check

module Fixture = Fixture.Make (struct let theories = ["Foundations.ClassicalBoolean"] end)
open Fixture

let prop s = Parser.parse_prop (Environment.syntax environment) s

let constructive_goal = World.intuitionistic

let () =
  run "reflexivity reports what it cannot prove" (fun () ->
      refused_with "not an equation" "refl: the goal is not an equation"
        (fun () -> prove ~bound:World.choice (prop "∀n:nat. n = n") refl_tac);
      refused_with "different sides" "refl: the two sides of the equation are not the same"
        (fun () -> prove ~bound:World.choice (prop "Zero = Suc Zero") refl_tac));
  run "a grade above the goal's bound is refused for grade" (fun () ->
      let goal = mk_goal ~bound:World.intuitionistic (prop "p") in
      check "admitting a classical grade to an intuitionistic goal is refused for grade"
        (match admit_grade "rule" goal World.classical with
         | () -> false
         | exception Refusal.Refused {origin = Refusal.Grade_exceeded; reason} ->
             reason = "rule: grade C exceeds the goal's grade I"
         | exception Refusal.Refused _ -> false));
  run "alternatives recover from a refusal of the step, never from a fault" (fun () ->
      let goal = mk_goal ~bound:World.intuitionistic (prop "p") in
      let refusing origin _ = Refusal.refuse_as origin "step: refused" in
      List.iter (fun origin ->
          check "an inapplicable, grade or kernel refusal falls through to the next alternative"
            (match (refusing origin <|> all_tac) goal with ([_], _) -> true | _ -> false
                                                         | exception Refusal.Refused _ -> false))
        [Refusal.Not_applicable; Refusal.Grade_exceeded; Refusal.Kernel_condition];
      let faulted action = match action () with
        | _ -> false | exception Refusal.Refused {origin = Refusal.Fault; _} -> true in
      check "a fault passes orelse" (faulted (fun () -> (refusing Refusal.Fault <|> all_tac) goal));
      check "and first" (faulted (fun () -> first [refusing Refusal.Fault; all_tac] goal));
      check "and try" (faulted (fun () -> try_ (refusing Refusal.Fault) goal)));
  run "a goal's variables cost each assumption once" (fun () ->
      (* A large locale's facts contain many separately built copies of
         common subterms. Each conclusion read anew is such a copy. *)
      let statement i = prop (Printf.sprintf "(p ∧ (q ⇒ r)) ∧ ((q ⇒ r) ∨ (p ∧ (q ⇒ r))) ∧ (z%d ⇒ (p ∧ (q ⇒ r)))" (i mod 50)) in
      let goal count =
        let statements = List.init count statement in
        let ctx = variable_set (free_variables_each statements) in
        {ctx; w = truth_term; bound = constructive_goal; ambient = [];
         asl = List.map (fun p -> "", Kernel.assume ~context:(Context.of_terms ctx) p) statements} in
      let small = goal 200 in
      check "the variables are those of the assumptions, sorted without duplicates"
        (List.equal term_equal (goal_frees small)
           (small.ctx @ variable_set (free_variables_of_list (List.map (fun (_, th) -> conclusion th) small.asl))));
      (* Each conclusion is a separately built copy, so the work of reading
         a hundred times as many grows a hundredfold, not quadratically. *)
      let work count = snd (Work_budget.measured (fun () -> ignore (goal_frees (goal count)))) in
      let small_work = work 200 and large_work = work 20_000 in
      check (Printf.sprintf "twenty thousand assumptions are read in linear work (%d against %d for two hundred)"
               large_work small_work)
        (small_work > 0 && large_work <= 200 * small_work));
  run "readable fresh names observe work limits" (fun () ->
      let variable = make_variable ("x", prop_type) in
      let avoid = List.init 20_000 (fun _ -> variable) in
      let before = ref 0. in
      let caught = match Work_budget.with_limit ~steps:1 ~poll:ignore (fun () ->
          before := Gc.allocated_bytes ();
          readable_variant avoid variable) with
        | exception Work_budget.Exhausted -> true
        | _ -> false in
      let allocated = Gc.allocated_bytes () -. !before in
      check (Printf.sprintf "fresh-name collection stops promptly (%.0f bytes)" allocated)
        (caught && allocated < 300_000.);
      check "names are avoided even when their types differ"
        (fst (destruct_variable (readable_variant [make_variable ("x", nat_type)] variable)) = "x'"));
  run "goal free-variable collection observes work limits" (fun () ->
      let goal = mk_goal ~bound:constructive_goal truth_term in
      let facts = List.init 20_000 (fun _ -> "", Logic.truth) in
      let goal = {goal with asl = facts} in
      let before = ref 0. in
      let caught = match Work_budget.with_limit ~steps:1 ~poll:ignore (fun () ->
          before := Gc.allocated_bytes ();
          goal_frees goal) with
        | exception Work_budget.Exhausted -> true
        | _ -> false in
      let allocated = Gc.allocated_bytes () -. !before in
      check (Printf.sprintf "assumption collection stops promptly (%.0f bytes)" allocated)
        (caught && allocated < 300_000.));
  run "introduced variables never share a name with the goal's" (fun () ->
      let nat_to_nat = make_function_type (nat_type, nat_type) in
      let f = make_variable ("x", nat_to_nat) and x = make_variable ("x", nat_type) in
      let goal = mk_goal ~bound:World.choice ~ctx:[ f ] (make_forall (x, make_equation (make_application (f, x), make_application (f, x)))) in
      match gen_tac goal with
      | [ subgoal ], _ ->
          check_eq "names in the context" ~show:(String.concat ", ") [ "x"; "x'" ]
            (List.sort compare (List.map (fun v -> fst (destruct_variable v)) subgoal.ctx))
      | _ -> check "one subgoal" false);
  run "grade bounds" (fun () ->
      let peirce = prop "∀p q. ((p ⇒ q) ⇒ p) ⇒ p" in
      let pv = make_variable ("p", prop_type) in
      let tac =
        repeat gen_tac >> disch_tac >> disj_cases_tac (Schemas.lem pv)
        >>> [ first_assum accept_tac;
              first_assum match_mp_tac >> disch_tac
              >> contr_tac (Logic.modus_ponens (Logic.not_elim (Conversion.assumption (make_negation pv))) (Conversion.assumption pv)) ]
      in
      refused_with "a classical case split is rejected at I" "disj_cases_tac: grade C exceeds the goal's grade I" (fun () -> prove ~bound:constructive_goal peirce tac);
      let th = prove ~bound:(World.classical) peirce tac in
      check "Peirce's law at C" (at World.classical th));
  run "context discipline" (fun () ->
      refused_with "a witness outside the goal's context is rejected" "exists_tac: the witness is not over the goal's context" (fun () ->
          prove ~bound:constructive_goal (prop "∃x:α. ⊤") (exists_tac (make_variable ("x", alpha_type)) >> accept_tac Logic.truth));
      let th = prove ~bound:constructive_goal ~ctx:[ make_variable ("x", alpha_type) ] (prop "∃x:α. ⊤")
          (exists_tac (make_variable ("x", alpha_type)) >> accept_tac Logic.truth) in
      check "with the variable in the context" (context th = [ make_variable ("x", alpha_type) ]));
  run "progress" (fun () ->
      let both = mk_goal ~bound:constructive_goal (prop "p ∧ q") in
      refused_with "a tactic that leaves the goal where it found it is refused" "changed: the goal is unchanged" (fun () -> changed all_tac both);
      check "one that splits the goal is not" (List.length (fst (changed conj_tac both)) = 2);
      check "nor is one that closes it"
        (fst (changed (accept_tac Logic.truth) (mk_goal ~bound:constructive_goal (prop "⊤"))) = []);
      check "so a tactic that can succeed without moving is iterated safely"
        (List.length (fst (repeat (changed (try_ conj_tac)) both)) = 2));
  run "repeat polls the active work budget" (fun () ->
      let goal = mk_goal ~bound:constructive_goal truth_term in
      check "a non-progressing repetition exhausts the budget"
        (match Work_budget.with_limit ~steps:100 ~poll:ignore (fun () -> repeat all_tac goal) with
         | exception Work_budget.Exhausted -> true
         | _ -> false);
      let polls = ref 0 in
      let exception Cancelled in
      check "cancellation propagates through repetition"
        (match Work_budget.with_limit ~steps:100 ~poll:(fun () -> incr polls; if !polls = 10 then raise Cancelled)
                 (fun () -> repeat all_tac goal) with
         | exception Cancelled -> true
         | _ -> false));
  run "repeat polls while scheduling child goals" (fun () ->
      let root = mk_goal ~bound:constructive_goal truth_term in
      let children = List.init 20_000 (fun _ -> {root with w = truth_term}) in
      let cancelled = ref false and before = ref 0. in
      let split _ = before := Gc.allocated_bytes (); cancelled := true; children, (fun _ -> Logic.truth) in
      let caught = match Work_budget.with_limit ~steps:100_000 ~poll:(fun () ->
          if !cancelled then raise Control_exception.Cancelled) (fun () -> repeat split root) with
        | exception Control_exception.Cancelled -> true
        | _ -> false in
      let allocated = Gc.allocated_bytes () -. !before in
      check (Printf.sprintf "cancellation interrupts scheduling promptly (%.0f bytes)" allocated)
        (caught && allocated < 300_000.);
      cancelled := false;
      (* A failure of the caller's poll is the caller's, not the tactic's:
         no attempt treats it as its own failure. *)
      check "a poll failure while scheduling reaches the caller"
        (match Work_budget.with_limit ~steps:100_000 ~poll:(fun () ->
             if !cancelled then (cancelled := false; failwith "poll")) (fun () -> repeat split root) with
         | exception Failure message -> String.equal message "poll"
         | _ -> false));
  run "repeat polls when assembling child outcomes" (fun () ->
      let root = mk_goal ~bound:constructive_goal truth_term in
      let children = List.init 200 (fun _ -> {root with w = truth_term}) in
      let completed = ref 0 and cancelled = ref false in
      let split goal =
        if goal == root then children, (fun _ -> Logic.truth)
        else begin
          incr completed;
          if !completed = 200 then cancelled := true;
          Refusal.refuse "leaf"
        end in
      check "cancellation after the last child interrupts assembly"
        (match Work_budget.with_limit ~steps:10_000 ~poll:(fun () ->
             if !cancelled then raise Control_exception.Cancelled) (fun () -> repeat split root) with
         | exception Control_exception.Cancelled -> true
         | _ -> false);
      completed := 0; cancelled := false;
      check "a poll failure during assembly reaches the caller"
        (match Work_budget.with_limit ~steps:10_000 ~poll:(fun () ->
             if !cancelled then (cancelled := false; failwith "poll")) (fun () -> repeat split root) with
         | exception Failure message -> String.equal message "poll"
         | _ -> false));
  run "repeat keeps depth-first order and its failure boundary" (fun () ->
      let p = make_variable ("p", prop_type) and q = make_variable ("q", prop_type) in
      let root = mk_goal ~bound:constructive_goal truth_term in
      let split goal =
        if goal != root then Refusal.refuse "leaf";
        [{goal with w = p}; {goal with w = q}], (function
            | [a; b] when alpha_equal (conclusion a) p && alpha_equal (conclusion b) q -> Logic.truth
            | _ -> failwith "wrong order") in
      let goals, justify = repeat split root in
      check "split goals remain in order" (List.map (fun g -> g.w) goals = [p; q]);
      check "the parent justification receives theorems in order"
        (alpha_equal (conclusion (justify [Conversion.assumption p; Conversion.assumption q])) truth_term);
      let polls = ref 0 in
      check "a nested poll failure reaches the caller"
        (match Work_budget.with_limit ~steps:10
                 ~poll:(fun () -> incr polls; if !polls = 3 then failwith "poll")
                 (fun () -> repeat split root) with
         | exception Failure message -> String.equal message "poll"
         | _ -> false);
      polls := 0;
      check "a root poll failure propagates"
        (match Work_budget.with_limit ~steps:10
                 ~poll:(fun () -> incr polls; if !polls = 2 then failwith "poll")
                 (fun () -> repeat split root) with
         | exception Failure message when String.equal message "poll" -> true
         | _ -> false));
  run "mapped tactic constructors charge eager work" (fun () ->
      let calls = ref 0 in
      let values = List.init 200 Fun.id in
      let make _ = incr calls; all_tac in
      let limited build = match Work_budget.with_limit ~steps:50 ~poll:ignore (fun () -> ignore (build make values)) with
        | exception Work_budget.Exhausted -> true
        | _ -> false in
      check "mapping a sequence observes the budget" (limited map_every);
      calls := 0;
      let (_ : tactic) = map_every make values in
      check "mapping remains eager" (!calls = 200));
  run "long tactic alternatives are tried iteratively" (fun () ->
      let goal = mk_goal ~bound:constructive_goal truth_term in
      let failures = List.init 50_000 (fun _ -> no_tac) in
      let tactics = failures @ [all_tac] in
      check "trying alternatives observes the active budget"
        (match Work_budget.with_limit ~steps:100 ~poll:ignore (fun () -> first tactics goal) with
         | exception Work_budget.Exhausted -> true
         | _ -> false);
      let goals, justify = first tactics goal in
      check "the final alternative succeeds without overflowing" (List.length goals = 1);
      check "its justification remains intact"
        (alpha_equal (conclusion (justify [Logic.truth])) truth_term);
      refused_with "no successful alternatives retain the failure" "no_tac" (fun () -> first failures goal));
  run "long tactic sequences construct and reconstruct iteratively" (fun () ->
      let goal = mk_goal ~bound:constructive_goal truth_term in
      let tactics = List.init 50_000 (fun _ -> all_tac) in
      check "applying the sequence observes the active budget"
        (match Work_budget.with_limit ~steps:100 ~poll:ignore (fun () -> every tactics goal) with
         | exception Work_budget.Exhausted -> true
         | _ -> false);
      let goals, justify = every tactics goal in
      check "the sequence retains the goal" (List.length goals = 1);
      check "the sequence reconstructs without overflowing"
        (alpha_equal (conclusion (justify [Logic.truth])) truth_term));
  run "wide tactic compositions reconstruct iteratively" (fun () ->
      let goal = mk_goal ~bound:constructive_goal truth_term in
      let count = 50_000 in
      let goals = List.init count (fun _ -> goal) in
      let truths = List.init count (fun _ -> Logic.truth) in
      let parent proofs =
        if List.length proofs <> count then failwith "wrong proof count";
        Logic.truth in
      let wide _ = goals, parent in
      check "wide tactic application charges the active budget"
        (match Work_budget.with_limit ~steps:100 ~poll:ignore (fun () -> then_ wide all_tac goal) with
         | exception Work_budget.Exhausted -> true
         | _ -> false);
      let tactics = List.init count (fun _ -> all_tac) in
      check "wide tactic-list application charges the active budget"
        (match Work_budget.with_limit ~steps:100 ~poll:ignore (fun () -> thenl wide tactics goal) with
         | exception Work_budget.Exhausted -> true
         | _ -> false);
      let _, justify = then_ wide all_tac goal in
      check "many child proofs are assembled without stack overflow"
        (alpha_equal (conclusion (justify truths)) truth_term);
      check "large proof assembly charges the active budget"
        (match Work_budget.with_limit ~steps:100 ~poll:ignore (fun () -> justify truths) with
         | exception Work_budget.Exhausted -> true
         | _ -> false);
      let gather _ = goals, parent in
      let _, justify = then_ all_tac gather goal in
      check "a single tactic's many subproofs are partitioned without stack overflow"
        (alpha_equal (conclusion (justify truths)) truth_term));
  run "repeat preserves composed justification evaluation order" (fun () ->
      let p = make_variable ("p", prop_type) and q = make_variable ("q", prop_type) in
      let root = mk_goal ~bound:constructive_goal truth_term in
      let order = ref [] in
      let children goal =
        [{goal with w = p}; {goal with w = q}], (fun _ -> Logic.truth) in
      let close goal =
        [], (fun _ -> order := goal.w :: !order; Logic.truth) in
      let run tactic =
        order := [];
        let goals, justify = tactic root in
        check "the composed tactic closes both branches" (goals = []);
        ignore (justify []);
        List.rev !order in
      let original = run (then_ children close) in
      let repeated = run (repeat (fun goal -> if goal == root then children goal else close goal)) in
      check "child justifications run in the same order as ordinary composition" (repeated = original));
  run "long repetitions and their justifications are stack safe" (fun () ->
      let remaining = ref 50_000 in
      let next goal =
        if !remaining = 0 then Refusal.refuse "finished";
        decr remaining;
        [goal], one_just in
      let goal = mk_goal ~bound:constructive_goal truth_term in
      let goals, justify = repeat next goal in
      check "the final goal remains" (List.length goals = 1 && !remaining = 0);
      check "the complete justification assembles without recursion"
        (alpha_equal (conclusion (justify [Logic.truth])) truth_term);
      check "assembling the justification charges the active budget"
        (match Work_budget.with_limit ~steps:100 ~poll:ignore (fun () -> justify [Logic.truth]) with
         | exception Work_budget.Exhausted -> true
         | _ -> false));
  run "progress observes the whole goal" (fun () ->
      let x = make_variable ("x", alpha_type) and y = make_variable ("y", alpha_type) in
      let goal = mk_goal ~bound:World.choice ~ctx:[x] truth_term in
      let moved name next =
        check name (match changed (fun _ -> [next], one_just) goal with [actual], _ -> actual == next | _ -> false) in
      moved "a replacement context of the same size is progress" {goal with ctx = [y]};
      moved "an ambient fact is progress" {goal with ambient = ["held", Logic.truth]};
      moved "a different grade allowance is progress" {goal with bound = World.intuitionistic};
      let with_fact = {goal with asl = ["a", Logic.truth]} in
      let changed_fact next = changed (fun _ -> [next], one_just) with_fact in
      check "a local fact's label matters" (List.length (fst (changed_fact {with_fact with asl = ["b", Logic.truth]})) = 1);
      check "a local fact's proof context matters"
        (List.length (fst (changed_fact {with_fact with asl = ["a", Conversion.weaken [x] Logic.truth]})) = 1);
      check "a local fact's grade matters"
        (List.length (fst (changed_fact {with_fact with asl = ["a", lift (World.classical) Logic.truth]})) = 1));
  run "goal ordering distinguishes facts available to a tactic" (fun () ->
      let p = make_variable ("p", prop_type) in
      let fact = Conversion.assumption p in
      let absent = mk_goal ~bound:World.choice p in
      let present = {absent with ambient = ["held", fact]} in
      check "an ambient fact makes the theorem applicable" (fst (accept_tac fact present) = []);
      refused_with "without the ambient fact the theorem is not applicable" "accept_tac: unexpected hypotheses" (fun () -> accept_tac fact absent);
      let module Goals = Map.Make (struct type t = goal let compare = compare_goal end) in
      let cached = Goals.empty |> Goals.add absent "refused" |> Goals.add present "accepted" in
      check "a cache retains distinct outcomes for the two goals"
        (Goals.cardinal cached = 2 && Goals.find absent cached = "refused" && Goals.find present cached = "accepted");
      check "a fact label is part of the key"
        (compare_goal present {present with ambient = ["other", fact]} <> 0));
  run "working with the assumptions" (fun () ->
      let two = mk_goal ~bound:constructive_goal (prop "(p:prop) ⇒ q ⇒ q ∧ p") in
      let stripped = List.hd (fst ((disch_tac >> disch_tac) two)) in
      check "first_assum leaves the assumption it used where it was"
        (match fst (first_assum (fun _ -> all_tac) stripped) with
        | [ g ] -> List.length g.asl = 2
        | _ -> false);
      let calls = ref 0 in
      let choose th =
        incr calls;
        if !calls = 1 then Refusal.refuse "constructor rejects this assumption";
        accept_tac th in
      check "first_assum skips constructor failures before trying the next fact"
        (match first_assum choose {stripped with w = conclusion (snd (List.nth stripped.asl 1))} with
         | [], _ -> !calls = 2
         | exception Refusal.Refused _ -> false
         | _ -> false);
      calls := 0;
      check "first_assum does not construct tactics after the first success"
        (match first_assum (fun th -> incr calls; if !calls > 1 then failwith "unneeded"; accept_tac th)
                 {stripped with w = conclusion (snd (List.hd stripped.asl))} with
         | [], _ -> !calls = 1
         | exception Refusal.Refused _ -> false
         | _ -> false);
      check "first_assum preserves cancellation from the constructor"
        (match first_assum (fun _ -> raise Control_exception.Cancelled) stripped with
         | exception Control_exception.Cancelled -> true
         | _ -> false);
      check "first_assum polls while choosing assumptions"
        (match Work_budget.with_limit ~steps:1 ~poll:ignore (fun () -> first_assum (fun _ -> all_tac) stripped) with
         | exception Work_budget.Exhausted -> true
         | _ -> false);
      check "and first_x_assum takes it out"
        (match fst (first_x_assum (fun _ -> all_tac) stripped) with
        | [ g ] -> List.length g.asl = 1
        | _ -> false);
      let many = {stripped with asl = List.init 200 (fun _ -> List.hd stripped.asl)} in
      let tried = ref 0 in
      check "first_x_assum charges rejected candidates"
        (match Work_budget.with_limit ~steps:50 ~poll:ignore (fun () ->
             first_x_assum (fun _ -> incr tried; no_tac) many) with
         | exception Work_budget.Exhausted -> !tried < 200
         | _ | exception Failure _ -> false);
      check "first_x_assum charges removing a selected fact"
        (match Work_budget.with_limit ~steps:50 ~poll:ignore (fun () ->
             first_x_assum (fun _ -> all_tac) many) with
         | exception Work_budget.Exhausted -> true
         | _ -> false);
      let polls = ref 0 in
      check "first_x_assum propagates a poll failure while removing a fact"
        (match Work_budget.with_limit ~steps:200 ~poll:(fun () ->
             incr polls; if !polls = 4 then failwith "poll failure") (fun () ->
             first_x_assum (fun _ -> all_tac) many) with
         | exception Failure message -> String.equal message "poll failure"
         | _ -> false);
      check "first_x_assum passes over an assumption the theorem-tactic refuses"
        (is_constructive
           (prove ~bound:constructive_goal (prop "∀p q. p ⇒ q ⇒ q")
              (repeat gen_tac >> repeat disch_tac >> first_x_assum accept_tac)));
      check "assum_list hands them over, and they stay put"
        (is_constructive
           (prove ~bound:constructive_goal (prop "∀p q. p ⇒ q ⇒ q ∧ p")
              (repeat gen_tac >> repeat disch_tac
              >> assum_list (function [ a; b ] -> accept_tac (Logic.conj a b) | _ -> no_tac))));
      let many = {stripped with asl = List.init 200 (fun _ -> List.hd stripped.asl)} in
      let invoked = ref false in
      check "assum_list charges collecting facts before invoking its callback"
        (match Work_budget.with_limit ~steps:50 ~poll:ignore (fun () ->
             assum_list (fun _ -> invoked := true; all_tac) many) with
         | exception Work_budget.Exhausted -> not !invoked
         | _ -> false));
  run "asserting a lemma" (fun () ->
      let both = mk_goal ~bound:constructive_goal (prop "(p:prop) ∧ q") in
      let assert_lemma lemma = subgoal_then lemma (fun _ -> all_tac) in
      check "the lemma is the first subgoal, and is assumed in the second"
        (match fst (assert_lemma qv both) with
        | [ lemma; rest ] -> alpha_equal lemma.w qv && lemma.asl = [] && List.length rest.asl = 1
        | _ -> false);
      check "and the two halves make one proof"
        (is_constructive
           (prove ~bound:constructive_goal (prop "∀p. p ⇒ p ∧ p")
              (gen_tac >> disch_tac >> assert_lemma pv
              >>> [ first_assum accept_tac; conj_tac >> first_assum accept_tac ])));
      check "subgoal_then hands the lemma over, and a tactic that checks hypotheses takes it"
        (is_constructive
           (prove ~bound:constructive_goal (prop "∀p q. p ⇒ q ⇒ p")
              (repeat gen_tac >> repeat disch_tac
              >> subgoal_then (make_conjunction (pv, qv)) (fun th -> accept_tac (Logic.left_conjunct th))
              >>> [ conj_tac >> first_assum accept_tac ])));
      refused_with "a lemma outside the goal's context is refused" "subgoal_then: the proposition is not over the goal's context" (fun () -> assert_lemma rv both);
      (* [drop] decides an arbitrary proposition, so its support is [C]: the
         lemma is refused where it is stated, not where it is proved. *)
      let classical = Library_fixture.load foundation "Foundations.ClassicalBoolean" in
      let drop = make_constant (Theory.signature classical) ("Foundations.ClassicalBoolean.drop", []) in
      let decided = make_equation (make_application (drop, pv), make_application (drop, pv)) in
      refused_with "and so is one whose statement reaches past the goal's bound" "subgoal_then: grade C exceeds the goal's grade I" (fun () ->
          assert_lemma decided both);
      check "where a classical bound takes it"
        (List.length (fst (assert_lemma decided { both with bound = World.classical })) = 2));
  run "fixed induction preserves possible empty-type dependencies" (fun () ->
      let x = make_variable ("x", alpha_type) in
      let original = mk_goal ~bound:World.choice ~ctx:[x] truth_term in
      let goals, justify = induct_on ["x"] (fun goal -> [goal], function
          | [theorem] -> theorem | _ -> failwith "expected one theorem") original in
      check "generalised goal retains its original context"
        (match goals with [goal] -> goal.ctx = [x] | _ -> false);
      let result = justify [Logic.generalise x Logic.truth] in
      check "specialisation restores the parameter dependency"
        (context result = [x] && alpha_equal (conclusion result) truth_term));
  run "induction reverts dependent proofs without dropping inhabitance" (fun () ->
      let n = make_variable ("n", nat_type) and x = make_variable ("x", alpha_type) in
      let predicate = make_variable ("P", make_function_type (nat_type, prop_type)) in
      let premise = make_application (predicate, n) in
      let assumed = Kernel.assume ~context:(Context.of_terms [n; x; predicate]) premise in
      let original = { (mk_goal ~bound:World.choice ~ctx:[n; x; predicate] premise) with asl = ["h", assumed] } in
      let goals, justify = induct_on ~arbitrary:["x"] ["n"]
          (fun goal -> [goal], function [th] -> th | _ -> failwith "expected one theorem") original in
      check "generalised goal has no specialised dependent fact"
        (match goals with [goal] -> goal.asl = [] && goal.ctx = original.ctx
          && alpha_equal goal.w (make_iterated_forall ([n; x], make_implication (premise, premise))) | _ -> false);
      let proof = Logic.generalise_list [n; x] (Logic.discharge premise assumed) in
      let result = finalise original (justify [proof]) in
      check "original proof dependency and empty-type context are restored"
        (List.equal term_equal (hypotheses result) [premise] && List.mem x (context result)));
  run "persistent proof editing" (fun () ->
      let goal = mk_goal ~bound:constructive_goal
          (Parser.parse_prop (Environment.syntax environment) "∀p. p ⇒ p") in
      let initial = Proof_state.start (Environment.signature environment) goal in
      let state = initial |> Proof_state.apply gen_tac |> Proof_state.apply disch_tac in
      refused_with "cannot finish an incomplete proof" "proof: unsolved goals" (fun () -> Proof_state.theorem state);
      let done_state = Proof_state.apply (first_assum accept_tac) state in
      let th = Proof_state.theorem done_state in
      check "checked proof" (is_constructive th && hypotheses th = []);
      check "the earlier state keeps its goal" (List.length (Proof_state.goals state) = 1);
      check "empty goals do not imply validity"
        (match initial |> Proof_state.apply (fun _ -> [], fun _ -> Logic.truth) |> Proof_state.finish with
         | Error (Proof_state.Unjustified {origin = None; reason}) -> reason = "proof: the proof has the wrong conclusion"
         | Ok _ | Error _ -> false));
  run "an idle domain lets go of the assumption lists whose variables it kept" (fun () ->
      let kept = Weak.create 1 in
      let ask () =
        let assumptions = [("h", Kernel.assume (prop "∀n:nat. n = n"))] in
        Weak.set kept 0 (Some assumptions);
        ignore (assumption_frees assumptions) in
      ask ();
      Gc.full_major ();
      check "the domain keeps the list it was last asked about" (Weak.check kept 0);
      Domain_cache.clear (); Gc.full_major ();
      check "an idle boundary releases it" (not (Weak.check kept 0)));
  finish ()
