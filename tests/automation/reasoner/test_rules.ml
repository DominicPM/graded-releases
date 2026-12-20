(* The ruleset: reading a theorem as a rule, and applying one. *)

open Graded
open Kernel
open Syntax
open Tactics
open Check

module Fixture = Fixture.Numerals ()
open Fixture

let prop s = Parser.parse_prop (Environment.syntax environment) s
let tm s = Parser.parse_term (Environment.syntax environment) s
let av = make_variable ("a", prop_type)
let bv = make_variable ("b", prop_type)
let classical = World.classical
let show = Printer.string_of_term (Printer.options (Environment.syntax environment))

let conj_i = prove ~bound:World.intuitionistic (prop "∀p q. p ⇒ q ⇒ p ∧ q") (Iprover.iprover [])
let disj_e = prove ~bound:World.intuitionistic (prop "∀p q r. p ∨ q ⇒ (p ⇒ r) ⇒ (q ⇒ r) ⇒ r") (Iprover.iprover [])
let conj_d = prove ~bound:World.intuitionistic (prop "∀p q. p ∧ q ⇒ p") (Iprover.iprover [])
let () =
  run "vacuous universal parameters retain their witness obligations" (fun () ->
      let quantified = prop "∀x:α. p" in
      let theorem = Conversion.assumption quantified in
      let goal = { (mk_goal ~bound:World.intuitionistic (prop "p")) with asl = ["all", theorem] } in
      let goals, _ = Rules.introduction_tactic theorem goal in
      check "an explicit rule asks for an inhabitant"
        (match goals with [goal] -> alpha_equal goal.w (prop "∃x:α. ⊤") | _ -> false);
      let rules = Rules.add_intros ~strict:true ~safe:true Rules.empty_rs [
          Logic.generalise (make_variable ("x", alpha_type)) (Conversion.reflexive (tm "(n:nat)"))] in
      check "a witness-dependent rule cannot be declared safe"
        (match Rules.intro_candidates rules (mk_goal ~bound:World.intuitionistic (prop "(n:nat) = n")) with
         | [rule] -> not (Rules.is_safe rule)
         | _ -> false));
  run "split registration validates the executable rule" (fun () ->
      let malformed = Conversion.reflexive (tm "Suc n") in
      refused_with "strict registration rejects an ordinary equation"
        "rule registration: split rule: its left side is not a variable applied to a variable"
        (fun () -> Rules.add_splits ~strict:true Rules.empty_rs [malformed]);
      let rules = (Environment.snapshot environment).reasoner in
      let retained = Rules.add_splits rules [malformed] in
      check "lenient registration cannot poison the existing case rules"
        (List.equal (fun a b -> compare_thm a b = 0) (Rules.split_rules retained) (Rules.split_rules rules));
      let malformed_branch = Conversion.assumption (prop "(P:nat → prop) n ⇔ (n = Zero ⇒ ⊤)") in
      refused_with "registration checks branch conclusions"
        "rule registration: split rule: a branch does not apply the predicate to its pattern"
        (fun () -> Rules.add_splits ~strict:true Rules.empty_rs [malformed_branch]));

  run "introduction rules" (fun () ->
      let goal = mk_goal ~bound:World.intuitionistic (prop "(a:prop) ∧ b") in
      check "a rule with two premises leaves them both, in order"
        (List.equal term_equal (List.map (fun g -> g.w) (fst (Rules.introduction_tactic conj_i goal))) [ av; bv ]);
      check "and its justification puts the theorem back together"
        (is_constructive
           (prove ~bound:World.intuitionistic (prop "∀a b. a ⇒ b ⇒ a ∧ b")
              (repeat gen_tac >> repeat disch_tac >> Rules.introduction_tactic conj_i >> first_assum accept_tac)));
      let identity = prove ~bound:World.intuitionistic (prop "∀p. p ⇒ p") (Iprover.iprover []) in
      refused_with "indexed registration still refuses an indiscriminate conclusion" "rule registration: its conclusion is a variable, so it would match every goal" (fun () ->
          Rules.add_intros ~strict:true Rules.empty_rs [identity]);
      let goals, justify = Rules.introduction_tactic identity goal in
      check "explicit selection retains the premise obligation"
        (List.equal term_equal (List.map (fun g -> g.w) goals) [goal.w]);
      let reconstructed = justify [assume ~context:(Context.of_terms goal.ctx) goal.w] in
      check "explicit selection cannot discard the required proof"
        (term_equal (conclusion reconstructed) goal.w && List.equal term_equal (hypotheses reconstructed) [goal.w]);
      refused_with "a specialised proposition variable remains rigid" "rule: the theorem's conclusion does not match the goal" (fun () ->
          Rules.introduction_tactic (Logic.specialise av identity) goal));
  run "elimination and destruction rules" (fun () ->
      check "the assumption an elimination used is gone from its subgoals"
        (let goal =
           {
             ctx = [ av; bv ];
             asl = [ ("", Conversion.assumption (prop "(a:prop) ∨ b")) ];
             ambient = [];
             w = prop "(b:prop) ∨ a";
             bound = World.intuitionistic;
           }
         in
         List.for_all
           (fun g -> not (List.exists (fun (_, th) -> alpha_equal (conclusion th) (prop "(a:prop) ∨ b")) g.asl))
           (fst (Rules.elimination_tactic disj_e goal))));
  run "elimination rules choose what their side conditions determine" (fun () ->
      (* An obtains rule for a limit: the major premise fixes the sequence and
         its limit, and only the side condition fixes the tolerance. *)
      let rule = Conversion.assumption (prop
          "∀s l e q. (C:α → α → prop) s l ⇒ (Pos:α → prop) e ⇒ (∀N. (B:α → α → α → α → prop) s l e N ⇒ q) ⇒ q") in
      let limit = Conversion.assumption (prop "(C:α → α → prop) x y") and positive = Conversion.assumption (prop "(Pos:α → prop) h") in
      let goal = mk_goal ~bound:World.intuitionistic (prop "∃M. (B:α → α → α → α → prop) x y h M") in
      let goal = { goal with asl = [ ("", limit); ("", positive) ];
                             ctx = context_union goal.ctx (variable_set (free_variables (conclusion limit) @ free_variables (conclusion positive))) } in
      (match fst (Rules.elimination_tactic rule goal) with
       | [ side; minor ] ->
           check "the side condition is the assumption that settled the tolerance" (alpha_equal side.w (conclusion positive));
           check "and the continuation assumes the obtained condition at that tolerance"
             (List.exists (fun (_, th) -> is_application (conclusion th) && alpha_equal (operator (conclusion th)) (tm "(B:α → α → α → α → prop) x y h")) minor.asl)
       | _ -> check "the rule leaves its side condition and its continuation" false);
      (* Applied to the goal as its thesis, as rule applies an obtains rule to
         obtain's claim, the continuation determines nothing: the other
         premises settle the parameters from the assumptions. *)
      check_eq "rule leaves the premises and the continuation at the settled instance"
        ~show:(String.concat "; ")
        (List.map show [ conclusion limit; conclusion positive; prop "∀N. (B:α → α → α → α → prop) x y h N ⇒ (∃M. B x y h M)" ])
        (List.map (fun g -> show g.w) (fst (Rules.introduction_tactic rule goal))));
  run "split rules" (fun () ->
      let bit = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment) "data bit = Off | On")) in
      check "a datatype registers its split rule as it is declared"
        (List.exists
           (fun th -> alpha_equal (conclusion th) (conclusion (Simp.mk_split bit.Datatype.cases)))
           (Rules.split_rules (Environment.snapshot environment).reasoner));
      let goal = mk_goal ~bound:World.intuitionistic (prop "P (b:bit)") in
      check "and a case analysis at a term gives one branch for each constructor"
        (match fst ((Rules.cases_tactic (Environment.snapshot environment).reasoner) (tm "(b:bit)") goal) with
        | [ g ] -> is_conjunction g.w
        | _ -> false);
      refused_with "where a type with no rule has no case analysis" "cases: no split rule for the type of the term" (fun () ->
          (Rules.cases_tactic (Environment.snapshot environment).reasoner) (tm "(x:α)") (mk_goal ~bound:World.intuitionistic (prop "P (x:α)"))));
  run "the excluded middle as a split rule" (fun () ->
      check "it is classical, and says so" (at World.classical Rules.lem_split);
      check "it is not in the default ruleset"
        (not
           (List.exists
              (fun th -> alpha_equal (conclusion th) (conclusion Rules.lem_split))
              (Rules.split_rules (Environment.snapshot environment).reasoner)));
      let rs = Rules.add_splits (Environment.snapshot environment).reasoner [ Rules.lem_split ] in
      check "and where it is added a proposition may be taken apart"
        (at World.classical
           (prove ~bound:classical (prop "∀p q. ((p ⇒ q) ⇒ p) ⇒ p") (Reasoner.force ~rs []))));
  run "the bound filters the rules" (fun () ->
      let rs = Rules.add_splits (Environment.snapshot environment).reasoner [ Rules.lem_split ] in
      let goal = mk_goal ~bound:World.intuitionistic pv in
      check "a classical rule is not offered under a constructive bound"
        (List.is_empty (Rules.split_candidates rs goal));
      check "where a classical bound offers it"
        (not (List.is_empty (Rules.split_candidates rs { goal with bound = classical }))));
  run "a rule is filed once, by its statement" (fun () ->
      let renamed = prove ~bound:World.intuitionistic (prop "∀a b. a ⇒ b ⇒ a ∧ b") (Iprover.iprover []) in
      let rs = Rules.add_intros Rules.empty_rs [ conj_i; conj_i; renamed ] in
      check_eq "registering a rule again, or an alpha-variant of it, adds nothing" ~show:string_of_int 1
        (List.length (Rules.intro_rules rs));
      let both = Rules.add_elims (Rules.add_dests Rules.empty_rs [ conj_d ]) [ disj_e ] in
      check_eq "while distinct rules under one bucket are both kept" ~show:string_of_int 2
        (List.length (Rules.elim_rules both)));
  run "imports retain canonical safe-first rule ranking" (fun () ->
      let safe = Rules.add_intros ~safe:true Rules.empty_rs [conj_i] in
      let unsafe = Rules.add_intros Rules.empty_rs [conj_i] in
      let goal = mk_goal ~bound:World.intuitionistic (prop "(a:prop) ∧ b") in
      let candidates left right = Rules.intro_candidates (Rules.merge [ left; right ]) goal in
      let left = candidates safe unsafe and right = candidates unsafe safe in
      let same_rule a b =
        Syntax.compare_thm (Rules.thm_of a) (Rules.thm_of b) = 0 && Rules.kind_of a = Rules.kind_of b
        && Rules.is_safe a = Rules.is_safe b in
      check "import permutations offer the same candidates" (List.equal same_rule left right);
      check "safe classification controls priority" (match left with
          | first :: second :: _ -> Rules.is_safe first && not (Rules.is_safe second)
          | _ -> false));
  run "choosing witnesses charges the request's budget" (fun () ->
      (* [R] is the conclusion, so [P] and [x] are left to the unification of
         the premises with the assumptions, each attempt a step. *)
      let rule = prove ~bound:World.intuitionistic (prop "∀(R:prop) (P:α → prop) (x:α). P x ⇒ (P x ⇒ R) ⇒ R") (Iprover.iprover []) in
      let goal = { (mk_goal ~bound:World.intuitionistic (prop "q")) with
                   asl = [ ("", Conversion.assumption (prop "(A:α → prop) a")); ("", Conversion.assumption (prop "(A:α → prop) a ⇒ q")) ] } in
      check "with room, the assumptions settle the witnesses" (not (List.is_empty (fst (Rules.introduction_tactic rule goal))));
      let control = Search_control.start { Search_control.default with max_steps = 1 } in
      let exhausted = match Rules.introduction_tactic ~step:(fun () -> Search_control.step control) rule goal with
        | _ -> false
        | exception Search_control.Resource_limit _ -> true in
      check "without, the enumeration stops at the budget" exhausted);
  finish ()
