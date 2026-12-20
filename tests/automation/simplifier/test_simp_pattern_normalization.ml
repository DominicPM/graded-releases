(** Rule arguments share the goal's certified normal forms, within its scope. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Numeral"; "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Algebra";
     "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Comparison"; "Arithmetic.Natural.Induction";
     "Data.Boolean.Basic"] end)

let header = "theory PatternNormalization where\nopen Arithmetic.Natural.Basic\nopen Data.Boolean.Basic\n"

let source = {|
def opaque : nat → nat where opaque n = Zero

lemma at_twenty_seven:
  shows opaque 27 = Zero
by (simp add: opaque.def)

def select : nat → nat → nat where select n x = x

lemma select_twenty_seven:
  shows select 27 x = x
by (simp add: select.def)

def guarded : nat → bool → nat where guarded n b = (if b then Zero else Suc Zero)

lemma guarded_twenty_seven:
  assumes b = True
    shows guarded 27 b = Zero
using assms
by (simp add: guarded.def)
|}

let check_source body = check_document Fixture.theory (header ^ source ^ body)

let () =
  run "fixed numerals match before and after constructor expansion" (fun () ->
      let expanded = String.concat " " (List.init 27 (fun _ -> "Suc (")) ^ "Zero" ^ String.make 27 ')' in
      let examples = {|
lemma same:
  shows opaque 27 = Zero
by (simp add: at_twenty_seven)

lemma with_parameter:
  shows select 27 x = x
by (simp add: select_twenty_seven)

lemma conditional:
  shows guarded 27 True = Zero
by (simp add: guarded_twenty_seven)
|} ^ "\nlemma expanded: shows opaque (" ^ expanded ^ ") = Zero\nby (simp add: at_twenty_seven)\n" in
      let result = check_source examples |> success in
      List.iter (fun name ->
          let theorem = List.hd (Theory.fact result.theory (Ident.of_string name)).theorems in
          check (name ^ ": normalized matching retains a closed constructive theorem")
            (List.is_empty (Kernel.hypotheses theorem) && List.is_empty (Kernel.context theorem) && World.equal (Kernel.grade theorem) World.intuitionistic))
        ["same"; "with_parameter"; "conditional"; "expanded"]);
  run "a normalized rule retains its conditions" (fun () ->
      rejected "the false branch cannot use the conditional rule" ~code:"proof.incomplete" ~message:"proof: unsolved goals"
        (check_source "lemma false_branch: shows guarded 27 False = Zero\nby (simp add: guarded_twenty_seven)\n"));
  run "prepared rules retain their proof grade" (fun () ->
      let theory = (check_source "" |> success).theory in
      let theorem = List.hd (Theory.fact theory (Ident.of_string "at_twenty_seven")).theorems in
      let classical = World.classical in
      let ss = Simp.addsimps (Theory.environment theory).simplifier [Kernel.lift classical theorem] in
      let term = Parser.parse_prop ~scope:(Theory.scope theory) (Theory.syntax theory) "opaque 27 = Zero" in
      let pending, _ = Simp.simp_tac_ss ss (Tactics.mk_goal ~bound:World.intuitionistic term) in
      check "a classical prepared pattern cannot discharge an intuitionistic goal" (not (List.is_empty pending));
      let proved = Tactics.prove ~bound:classical term (Simp.simp_tac_ss ss) in
      check "the successful proof retains the rule's grade" (World.equal (Kernel.grade proved) classical
        && List.is_empty (Kernel.hypotheses proved) && List.is_empty (Kernel.context proved)));
  run "closed argument normalization uses the current visible rules only" (fun () ->
      let aliases = {|
def token : nat where token = Suc Zero

lemma at_token:
  shows opaque token = Zero
by (simp add: opaque.def)
|} in
      check_ok "an ordinary closed alias is normalized too"
        (check_source (aliases ^ "lemma expanded: shows opaque (Suc Zero) = Zero\nby (simp only: at_token token.def)\n"));
      rejected "a previous invocation does not leak its prepared pattern" ~code:"proof.failed" ~message:"simp: nothing to simplify"
        (check_source (aliases ^ "lemma unavailable: shows opaque (Suc Zero) = Zero\nby (simp only: at_token)\n")));
  run "a literal meets a rule written in its instance's value" (fun () ->
      (* [0] at ℕ is its instance's value [Zero] by the dictionaries, so a
         rule written in either form meets a goal written in the other
         without the simpset's own literal equation. *)
      check_ok "a rule in constructors meets the literal, and one at the literal meets constructors"
        (check_source {|
lemma at_zero:
  shows opaque Zero = Zero
by (simp add: opaque.def)

lemma select_zero:
  shows select 0 x = x
by (simp add: select.def)

lemma literal:
  shows opaque 0 = Zero
by (simp only: at_zero)

lemma constructor:
  shows select Zero (Suc x) = Suc x
by (simp only: select_zero)
|});
      (* A fact in constructors rewrites a goal at the literal to the
         fact's right side, which then stands beside the goal's own
         literal: the two are one term. *)
      check_ok "a rewrite through the literal leaves no constructor apart from its literal"
        (check_source {|
lemma beside:
  assumes fact: select (Suc n) Zero = opaque Zero
      and count: Suc n = m
    shows select m 0 = opaque 0
using fact
by (simp only: count)
|}));
  run "a closed argument a rule misses costs work linear in its size" (fun () ->
      (* Unfolding a chain such as [in_order s k ops] assumes a fact about
         the natural [Suc (… 0)] of each position, and each such rule is
         tried at every later position. It was compared with the position
         part by part, the dictionaries of each part normalised again, at
         the square of the position's size for every rule tried. *)
      let theory = (check_source "" |> success).theory in
      let control = Search_control.start Search_control.default in
      let ss = Simp.clear_simps (Theory.simplifier theory ~control) in
      let term text = Parser.parse_prop ~scope:(Theory.scope theory) (Theory.syntax theory) text in
      let at k = term (Printf.sprintf "(p : nat → prop) (%s0%s)"
                         (String.concat "" (List.init k (fun _ -> "Suc ("))) (String.make k ')')) in
      let cost k =
        let ss = Simp.addsimps ss [Conversion.assumption (at k)] in
        let target = at (k + 1) in
        let result, steps = work (fun () -> Simp.simp_conversion ss target) in
        check "the rule leaves the later position alone"
          (Kernel.alpha_equal (Syntax.right_side (Kernel.conclusion result)) target);
        steps in
      let small = cost 100 and large = cost 200 in
      check (Printf.sprintf "twice the size costs at most thrice the work (%d, then %d)" small large)
        (large <= 3 * small));
  run "an equation of two closed naturals is the simpset's arithmetic" (fun () ->
      (* Reflexivity equates the literal with its value only as arguments
         in a common context. Compared whole, Suc Zero = 1 states their
         values' equality, which simp only leaves to its facts: closing it
         first would keep a rule written at 1 = 1 from meeting the term
         that holds it. *)
      rejected "simp only does not decide an equation of closed naturals" ~code:"proof.failed"
        ~message:"simp: nothing to simplify"
        (check_source "lemma whole: shows Suc Zero = 1\nby (simp only: opaque.def)\n");
      check_ok "a rule at the literal's comparison meets the constructors' comparison"
        (check_source {|
def compare : nat → prop → nat where compare n p = n

lemma compared:
  assumes rule: compare 1 ((1 : nat) = 1) = Zero
    shows compare (Suc Zero) (Suc Zero = 1) = Zero
by (simp only: rule)
|}));
  run "a rule's bound under a binder is not prepared to meet a premise's other bound" (fun () ->
      (* all_less_suc is a rule at ∀k < Suc n, which the goal's own normal
         form writes ∀k ≤ n. Preparing the rule to meet that form split
         every bounded premise into its part below n and its instance at
         n, which auto could then no longer instantiate at Zero, at k, or
         at an index bounded by a smaller number. *)
      check_ok "bounded premises keep their bounds where auto instantiates them" (check_source {|
lemma shifted:
  fixes P : nat → prop
  assumes all: ∀i. i < Suc n ⇒ P i
    shows P Zero ∧ (∀j. j < n ⇒ P (Suc j))
using all
by auto

lemma partial:
  fixes P : nat → prop
  assumes sums: ∀k ≤ n. P k
      and within: Suc k ≤ n
    shows P (Suc k)
using sums within
by auto

lemma previous:
  fixes P : nat → prop
  assumes lower: ∀m ≤ Suc K. P m
    shows ∀m ≤ K. P m
using lower
by auto
|}));
  finish ()
