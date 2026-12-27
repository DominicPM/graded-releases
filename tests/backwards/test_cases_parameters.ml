(** Compound cases refer to the statement's parameters, in their real scope. *)
open Graded
open Check

let checked = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "CaseParameters" {|theory CaseParameters where
open import Arithmetic.Natural.Basic
open import Arithmetic.Natural.Comparison
import Arithmetic.Natural.Decision
open import Data.Boolean.Basic
open import Data.List.Basic
open import Order.Linear

/// Two distinct cases with a constructive exhaustive split.
data tone = Dusk | Dawn

/// Interchange the two constructors.
fun flip : tone → tone where
  flip Dusk = Dawn |
  flip Dawn = Dusk

/// A finite tail used to retain unrelated quantified conclusion parameters.
data tones = Empty | Link tone tones

/// A compound application mentioning only already-fixed arguments.
def retained : (tone → tone) → tones → tones where
  retained state older = older

/// A compound term refers to its implicitly quantified input.
lemma compound:
  shows flip (flip value) = value
proof (cases ((λbound : tone. bound) value))
  case Dusk
  then show ?thesis
    by simp
next
  case Dawn
  then show ?thesis
    by simp
qed

/// A method script has the same parameter scope as a structured header.
lemma script:
  shows flip (flip value) = value
by (cases ((λbound : tone. bound) value); simp)

/// A bare parameter retains its existing minimal-prefix case interface.
lemma named:
  shows flip (flip value) = value
by (cases value; simp)

/// An already fixed parameter keeps its existing identity.
lemma explicit:
  fixes value : tone
  shows flip (flip value) = value
by (cases ((λbound : tone. bound) value); simp)

/// Case analysis on fixed inputs leaves later quantified parameters in place.
/// This is the scoping shape of SAT watch ordering's maximal-head proof.
lemma retained_quantified_conclusion:
  fixes state : tone → tone
    and older : tones
    and literal : tone
  shows ∀u rest. Link literal older = Link u rest ⇒ literal = u
proof (cases (retained state older))
  case Empty
  show ?thesis
    by simp
next
  case (Link head tail)
  show ?thesis
    by simp
qed

/// The two parameters of a natural comparison are the actual goal inputs.
lemma comparison:
  shows (if (m : ℕ) ≤? n then m else n) ≤ n
proof (cases (m ≤ n))
  case True
  then show ?thesis
    by simp
next
  case False
  then show ?thesis
    by simp
qed

/// A case analysis on a Boolean test rewrites nothing: the goal keeps the
/// call [length (a # xs)] that [length]'s equation would write as a
/// successor, so a fact stated with that call closes it by assumption.
lemma boolean_test_keeps_goal:
  fixes a b : ℕ
    and xs : list ℕ
    and P : ℕ → prop
  assumes P (length (a # xs))
  shows P (length (a # xs))
using assms by (cases (a ≤? b)) assumption

/// A fact whose left side the simplifier would rewrite does not rewrite the
/// simplified goal when it is cited as a rule, but it does as a premise, which
/// is simplified as the goal is.
lemma boolean_test_premise:
  fixes a b : ℕ
    and xs : list ℕ
    and P : ℕ → prop
  assumes P (length (a # xs))
  shows P (length (if a ≤? b then a # xs else a # xs))
using assms by (cases (a ≤? b)) simp
|}

let theory = checked.theory
let statement text = Theory.parse_term theory text
let goal text = Tactics.mk_goal ~bound:World.intuitionistic (statement text)

let () =
  run "case splitting exposes parameters without prematurely introducing premises" (fun () ->
      let arguments text = match (script text).node with
        | Proof_script.Call (_, arguments) -> arguments
        | _ -> assert false in
      let control () = Search_control.start Search_control.default in
      let named = goal "∀value:tone. ∀p:prop. p ⇒ flip (flip value) = value" in
      let _, (goals, _) = Proof_induction.case_split ~control:(control ())
          ~term:(fun _ _ -> failwith "the named parameter should be resolved directly")
          theory (arguments "cases value") named in
      check "the bare-name interface still resolves its actual parameter directly"
        (List.length goals = 2);
      let variable = Theory.parse_term theory "(v : tone)" in
      let focused = {(goal "∀p:prop. p ⇒ flip (flip (v : tone)) = v") with ctx = [variable]} in
      let _, (goals, _) = Proof_induction.case_split ~control:(control ())
          ~term:(fun _ _ -> variable) theory (arguments "cases ((λbound:tone. bound) v)") focused in
      check "a fixed compound term preserves unrelated binders and premises"
        (List.for_all (fun (goal : Tactics.goal) ->
            let premise, conclusion = Syntax.destruct_implication goal.w in
            Syntax.is_forall conclusion
            && List.equal Kernel.term_equal goal.ctx [variable]
            && not (List.exists (fun (_, th) -> Kernel.alpha_equal (Kernel.conclusion th) premise) goal.asl)) goals));
  run "fixed free variables and assumptions survive leading parameter introduction" (fun () ->
      let variable = Theory.parse_term theory "(v : tone)" in
      let premise = statement "(v : tone) = Dusk" in
      let focused = { (goal "∀p:prop. p ⇒ flip (v : tone) = Dawn") with
          ctx = [variable]; asl = ["given", Kernel.assume ~context:(Kernel.Context.of_terms [variable]) premise]} in
      let theorem = Proof_method.prove theory focused
          (script "cases ((λbound:tone. bound) v); simp add: given") |> success in
      check "the proof still has precisely the supplied variable and premise"
        (List.equal Kernel.term_equal (Kernel.context theorem) [variable]
         && List.equal Kernel.term_equal (Kernel.hypotheses theorem) [premise]
         && Kernel.alpha_equal (Kernel.conclusion theorem) focused.w
         && is_constructive theorem));
  run "case parameter exposure neither proves a false identity nor adds classical strength" (fun () ->
      let unused = Option.get (Kernel.axiom Kernel.Signature.initial "excluded_middle") in
      let named = Theory.publish theory (Ident.of_string "CaseParameters.unused_classical") [unused] in
      let identity = Proof_method.prove named (goal "∀value:tone. flip (flip value) = value")
          (script "cases ((λbound:tone. bound) value); simp") |> success in
      check "an unused stronger global fact does not strengthen the result"
        (closed_constructive identity && not (List.mem "excluded_middle" (Kernel.axiom_dependencies identity)));
      check "opposite constructors remain distinct"
        (Result.is_error (Proof_method.prove theory (goal "∀value:tone. flip value = value")
            (script "cases ((λbound:tone. bound) value); simp")));
      let excluded = goal "∀p:prop. p ∨ ¬p" in
      check "an undecidable proposition is not split at I"
        (Result.is_error (Proof_method.prove theory excluded
            (script "cases ((λbound:prop. bound) p); auto")));
      let classical = {excluded with bound = World.classical} in
      let theorem = Proof_method.prove theory classical
          (script "cases ((λbound:prop. bound) p); auto") |> success in
      check "the explicit stronger case split retains its real grade"
        (at World.classical theorem));
  finish ()
