(** Explicit checked dictionary equations survive a narrower caller's visibility. *)
open Graded
open Check
open Kernel

module Fixture = Fixture.Make (struct let theories = ["Arithmetic.Natural.Addition"] end)

let theory = (success (check_document Fixture.theory {|theory ExplicitEvidence where
/// An implementation withheld from the computation by the test environment.
def hidden : ℕ → ℕ where hidden n = n

/// A constant whose definition the test's explicit evaluation does not see.
def veiled : ℕ → ℕ where veiled n = Zero

/// A count down to zero.
fun count : ℕ → ℕ where
  count Zero = Zero |
  count (Suc n) = count n

/// A simplifier rule whose pattern mentions the veiled constant.
lemma count_veiled [simp]:
  shows count (veiled n) = Zero
by (simp add: veiled.def)
|})).theory
let parse = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory)
let fact name = (Theory.fact theory (Ident.of_string name)).theorems
let evidence = fact "Prelude.Addition.plus_nat.add.simps" @ fact "Prelude.Addition.plus_nat.unfoldings"
let environment control =
  let algebra = Theory.algebra theory ~control ~show:(Printer.string_of_term (Printer.options (Theory.syntax theory))) in
  let env = Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra in
  {env with Computation.definitions = (fun name ->
       if String.starts_with ~prefix:"Prelude.Addition." name
          || String.starts_with ~prefix:"ExplicitEvidence.hidden" name then [] else env.definitions name)}

let () =
  run "supplied evidence computes where the equations are withheld" (fun () ->
      let control = Search_control.start Search_control.default in
      let env = environment control in
      let term = parse "(Suc Zero) + (Suc Zero)" in
      let expected = parse "Suc (Suc Zero)" in
      let goal = Tactics.mk_goal ~bound:World.intuitionistic (Syntax.make_equation (term, expected)) in
      let theorem = Computation.compute_conversion env goal evidence term in
      check "supplied equations fully compute a non-propositional result"
        (Kernel.alpha_equal (Syntax.right_side (conclusion theorem)) expected);
      check "the actual source evidence remains signature-admitted and constructive"
        (Signature.admits (Theory.signature theory) theorem && closed_constructive theorem);
      let hidden = parse "ExplicitEvidence.hidden ((Suc Zero) + (Suc Zero))" in
      check "a constant without equations is left in the residual"
        (match Computation.compute_conversion env goal evidence hidden with
         | theorem -> Kernel.alpha_equal (Syntax.right_side (conclusion theorem)) (parse "ExplicitEvidence.hidden (Suc (Suc Zero))")
         | exception Refusal.Refused _ -> false));
  run "explicit evaluation names only the hidden constants it meets" (fun () ->
      let control = Search_control.start Search_control.default in
      let algebra = Theory.algebra theory ~control ~show:(Printer.string_of_term (Printer.options (Theory.syntax theory))) in
      let env = Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra in
      let env = {env with Computation.explicit = true; visible_definitions = (fun name ->
          if String.starts_with ~prefix:"ExplicitEvidence.veiled" name then [] else env.visible_definitions name)} in
      let term = parse "count (Suc (Suc (Suc (Suc (Suc (Suc Zero))))))" in
      let goal = Tactics.mk_goal ~bound:World.intuitionistic (Syntax.make_equation (term, parse "Zero")) in
      match Computation.evaluate (Computation.evaluator ~limit:2 env goal []) term with
      | _ -> check "two rewrites do not count six down" false
      | exception Search_control.Resource_limit limit ->
          check (Printf.sprintf "a constant only a rule's pattern mentions is not named: %s" limit.message)
            (not (contains limit.message "veiled")));
  run "guarded callback trace forwarding records one event" (fun () ->
      let events = ref 0 in
      let control = Search_control.start {Search_control.default with
          trace = Some (fun _ -> incr events)} in
      let env = environment control in
      let outcome, report = Proof_trace.record ~level:Proof_trace.Events
          Proof_trace.Engine "guarded forwarding" (fun () ->
            Computation.protect_callbacks env (fun guarded ->
                Search_control.report guarded.algebra.control ~engine:"fixture" "one event")) in
      check "the guarded action succeeds" (match outcome with Ok () -> true | Error _ -> false);
      check "the configured trace receives one event" (!events = 1);
      check "the proof recorder receives that event exactly once"
        (List.length report.root.children = 1));
  finish ()
