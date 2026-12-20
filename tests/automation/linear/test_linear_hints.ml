(** The native linear programming search's reported routes and its optional
    performance check on the 1,649-row Flyspeck programme. *)
open Graded
open Check

let kepler_workload = Array.length Sys.argv = 2 && Sys.argv.(1) = "--kepler"

let theory =
  let name, text =
    if kepler_workload then
      "KeplerProgramme", In_channel.with_open_bin "automation/linear/kepler_programme.grd" In_channel.input_all
    else
      "LinearHints", {|theory LinearHints where
open import Arithmetic.Rational.Basic
open import Optimisation.Basic
open import Optimisation.Linear.Examples.Basic
open import Optimisation.Linear.Model
import Optimisation.Linear.Reflection
|} in
  (Library_fixture.load_text (Foundation.create (Bootstrap.create ())) name text).theory

let environment () =
  let control = Search_control.start Search_control.default in
  let algebra = Theory.algebra theory ~control ~show:(Printer.string_of_term (Printer.options (Theory.syntax theory))) in
  Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra

let goal = Tactics.mk_goal ~bound:World.choice Syntax.truth_term

let registration =
  match Reflection_registry.find (Theory.reflections theory) (Ident.of_string "Optimisation.Linear.Reflection.rational_programmes") with
  | Some entry -> entry
  | None -> failwith "the registration is not visible"

let kepler = "((kepler, Holds Infeasible) : programme ℕ ℚ × claim (ℕ → ℚ) ℚ)"

(* The search refutes the programme through the repaired weights in
   between 4.5 and 6 million native steps; the allowance is twice that. *)
let allowance = 12_000_000

(* What the native search reported for a question, which it must answer. *)
let reports environment question =
  let search = Reflection_registry.term registration "search" in
  match Native_search.propose ~allowance:Computation.default_limit ~accept:Fun.id environment goal ~search (Theory.parse_term theory question) with
  | Proposed (_, reading) -> String.concat "; " reading.reports
  | Unregistered -> failwith "no provider is registered"
  | Unavailable reason | Exhausted reason | Refused reason | Stale reason -> failwith ("the provider proposes nothing: " ^ reason)

let () =
  Native_providers.install ();
  if kepler_workload then
    run "the Flyspeck programme is refuted within a bounded allowance" (fun () ->
      let procedure = Reflection_registry.procedure registration in
      let target = Tactics.mk_goal ~bound:World.choice
          (Kernel.make_application (Reflective.interpretation procedure, Theory.parse_term theory kepler)) in
      let goals, justify = Reflective_search.tactic ~work:allowance (environment ()) [registration] target in
      match goals with
      | [] -> ignore (justify [])
      | _ -> failwith "the method left goals within the allowance")
  else
    run "the native search reports the route it took" (fun () ->
      let environment = environment () in
      let refuted = reports environment "(contradictory, Holds Infeasible)" in
      check ("a contradiction is refuted by the hinted weights: " ^ refuted) (contains refuted "route 0");
      let solved = reports environment "(diet, Attains (34 / 5 : ℚ))" in
      check ("an optimum is found from the hinted rows: " ^ solved) (contains solved "route 1"));
  finish ()
