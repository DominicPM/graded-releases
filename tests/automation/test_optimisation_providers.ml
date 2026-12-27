(** The native providers of the optimisation searches agree with the
    kernel.

    For a problem of each network registration, of the linear programming
    registration, of the mixed integer programming registration, of the
    knapsack, bin packing and constraint model registrations and of the
    weighted maximum satisfiability registration from the library's
    examples, the certificate
    the generated search proposes natively, reading the problem term
    through the kernel's evaluation, is the certificate the kernel computes
    by evaluating the search itself. Where the kernel leaves an integer
    as the class of a representative, the checker accepts both forms. The
    routing heuristics agree with the kernel on tours, routes and multipliers
    for a small instance. *)
open Graded
open Check

(* The owners of the mixed integer checker's equations are imported, since
   its registration exports none, so that the checker decides certificates
   here. *)
let problems = {|theory OptimisationProblems where
import Algebra.BigOperators.List
import Algebra.Fold.List
import Algebra.LinearInequalities.Sparse.Basic
import Algebra.LinearInequalities.Sparse.Certificate
import Algebra.LinearInequalities.Sparse.Transfer
open import Arithmetic.Integer.Basic
import Arithmetic.Integer.Cast
open import Arithmetic.Integer.Equality
open import Arithmetic.Integer.Order
open import Arithmetic.Natural.Addition
import Arithmetic.Natural.Algebra
import Arithmetic.Natural.Decision
open import Arithmetic.Rational.Basic
import Arithmetic.Rational.CharacteristicZero
import Arithmetic.Rational.Order
import Data.Boolean.Basic
open import Data.List.Basic
import Data.List.Deduplicate
import Data.Maybe.Basic
open import Data.Nat.Equality
import Function.Basic
open import Logic.Propositional.CNF.Basic
open import Optimisation.Basic
import Optimisation.Constraint.Certificate
open import Optimisation.Constraint.Examples
import Optimisation.Constraint.Explanation
import Optimisation.Constraint.Global.Global
open import Optimisation.Constraint.Model
import Optimisation.Constraint.Problem
import Optimisation.Constraint.Propagator
import Optimisation.Constraint.Reflection
import Optimisation.Integer.Certificate
open import Optimisation.Integer.Examples.Basic
import Optimisation.Integer.Model as Integer
import Optimisation.Integer.Reflection
import Optimisation.Linear.Certificate
import Optimisation.Linear.Duality
open import Optimisation.Linear.Examples.Basic
open import Optimisation.Linear.Model
import Optimisation.Linear.Reflection
open import Optimisation.MaxSAT.Basic
open import Optimisation.MaxSAT.Examples.Basic
import Optimisation.MaxSAT.Reflection
open import Optimisation.Network.Basic
open import Optimisation.Network.Examples.Basic
import Optimisation.Network.Reflection.Assignment
import Optimisation.Network.Reflection.MaxFlow
import Optimisation.Network.Reflection.MinCostFlow
import Optimisation.Network.Reflection.Transport
open import Optimisation.Packing.Examples.Basic
open import Optimisation.Packing.Knapsack
import Optimisation.Packing.Reflection.BinPacking
import Optimisation.Packing.Reflection.Knapsack
open import Optimisation.Routing.Construction
open import Optimisation.Routing.LocalSearch
open import Optimisation.Routing.Model
import Optimisation.Routing.Reflection.Travelling
import Optimisation.Routing.Reflection.VehicleRouting
open import Optimisation.Routing.Subgradient
import Order.Comparison
import Order.Linear

/// The maximum flow problem of the classic network, with its optimum.
def classic_problem : network ℕ ℤ × ℕ × ℕ × claim (ℕ → ℕ → ℤ) ℤ where
  classic_problem = (classic_network, 0, 5, Attains 23)

/// The cheapest shipment of four units, with its optimum.
def shipping_problem : network ℕ ℤ × (ℕ → ℕ → ℤ) × (ℕ → ℤ) × claim (ℕ → ℕ → ℤ) ℤ where
  shipping_problem = (shipping_network, shipping_cost, shipping_supply, Attains 14)

/// The cheapest assignment of three workers, with its optimum.
def task_problem : ℕ × (ℕ → ℕ → ℤ) × claim (ℕ → ℕ) ℤ where
  task_problem = (3, task_cost, Attains 5)

/// The cheapest freight plan, with its optimum.
def freight_problem : ℕ × ℕ × (ℕ → ℤ) × (ℕ → ℤ) × (ℕ → ℕ → ℤ) × claim (ℕ → ℕ → ℤ) ℤ where
  freight_problem = (2, 3, freight_supply, freight_demand, freight_cost, Attains 150)

/// The cheapest diet, with its optimum.
def diet_problem : programme ℕ ℚ × claim (ℕ → ℚ) ℚ where
  diet_problem = (diet, Attains (34 / 5))

/// The most profitable workshop plan, with its optimum.
def workshop_problem : programme ℕ ℚ × claim (ℕ → ℚ) ℚ where
  workshop_problem = (workshop, Attains 4040)

/// The contradictory programme, claimed infeasible.
def contradictory_problem : programme ℕ ℚ × claim (ℕ → ℚ) ℚ where
  contradictory_problem = (contradictory, Holds Infeasible)

/// The unlimited programme, claimed unbounded.
def unlimited_problem : programme ℕ ℚ × claim (ℕ → ℚ) ℚ where
  unlimited_problem = (unlimited, Holds Unbounded)

/// Whole planks from a board, with the optimum of one plank.
def planks_problem : Integer.programme ℕ ℚ × claim (ℕ → ℚ) ℚ where
  planks_problem = (planks, Attains 1)

/// Halving over the integers, claimed infeasible.
def halving_problem : Integer.programme ℕ ℚ × claim (ℕ → ℚ) ℚ where
  halving_problem = (halving, Holds Infeasible)

/// The hiking knapsack of capacity 10, with its optimum.
def hiking_problem : list (item ℤ) × ℕ × claim (list (item ℤ)) ℤ where
  hiking_problem = (hiking_items, 10, Attains 90)

/// The classic knapsack of capacity 165, with its optimum.
def classic_knapsack_problem : list (item ℤ) × ℕ × claim (list (item ℤ)) ℤ where
  classic_knapsack_problem = (classic_items, 165, Attains 309)

/// Fourteen bins for the uniform sizes within 150, with the optimum.
def uniform_problem : list ℕ × ℕ × claim (list (list ℕ)) ℕ where
  uniform_problem = (uniform_sizes, 150, Attains 14)

/// Four bins for the threshold sizes within 100, with the optimum.
def threshold_problem : list ℕ × ℕ × claim (list (list ℕ)) ℕ where
  threshold_problem = (threshold_sizes, 100, Attains 4)

/// Sizes with one item larger than the capacity, claimed infeasible.
def oversized_problem : list ℕ × ℕ × claim (list (list ℕ)) ℕ where
  oversized_problem = ([3; 12; 4], 10, Holds Infeasible)

/// The job shop, claimed schedulable as the optimum zero without an
/// objective.
def schedulable_problem : list constraint × list (ℤ × ℕ) × claim (list ℤ) ℤ where
  schedulable_problem = (shop, [], Attains 0)

/// A variable at most $-1$ and at least $0$, claimed infeasible.
def clash_problem : list constraint × list (ℤ × ℕ) × claim (list ℤ) ℤ where
  clash_problem = ([Linear [(1, 0)] (-1); Linear [(-1, 0)] 0], [], Holds Infeasible)

/// The job shop, with its least makespan.
def shop_problem : list constraint × list (ℤ × ℕ) × claim (list ℤ) ℤ where
  shop_problem = (shop, [(1, 4)], Attains 7)

/// The cheapest cover of three variables, with its optimum.
def cover_problem : wcnf ℕ × claim (ℕ → Data.Boolean.Basic.bool) ℕ where
  cover_problem = (cover, Attains 2)

/// Two variables of which one must hold, with its optimum.
def either_problem : wcnf ℕ × claim (ℕ → Data.Boolean.Basic.bool) ℕ where
  either_problem = (either, Attains 1)

/// Contradictory hard clauses, claimed infeasible.
def contradiction_problem : wcnf ℕ × claim (ℕ → Data.Boolean.Basic.bool) ℕ where
  contradiction_problem = (WCNF [[Positive 0]; [Negative 0]] [], Holds Infeasible)

/// The distances between five towns.
def towns : ℕ → ℕ → ℕ where
  towns = table_distance [[0; 3; 4; 2; 7]; [3; 0; 4; 6; 3]; [4; 4; 0; 5; 8]; [2; 6; 5; 0; 6]; [7; 3; 8; 6; 0]]

/// The demands of the towns other than the depot `0`.
def town_demand : ℕ → ℕ where
  town_demand = table_demand [0; 1; 2; 1; 2]
|}

(* The problems' imports come from the library's checked theory images,
   so that only theories changed since the last run are checked again. *)
let theory = (snd (Library_fixture.load_with (Foundation.create (Bootstrap.create ())) "OptimisationProblems" problems)).theory

let environment () =
  let control = Search_control.start Search_control.default in
  let algebra = Theory.algebra theory ~control ~show:(Printer.string_of_term (Printer.options (Theory.syntax theory))) in
  Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra

let problem name = Kernel.make_constant (Theory.signature theory) ("OptimisationProblems." ^ name, [])

let search registration =
  match Reflection_registry.find (Theory.reflections theory) (Ident.of_string registration) with
  | Some entry -> Reflection_registry.term entry "search"
  | None -> failwith ("no registration " ^ registration)

let goal = Tactics.mk_goal ~bound:World.choice Syntax.truth_term

(* Why the registration's checker refuses a certificate for a problem,
   computing in the kernel as the method does, if it does. *)
let refusal environment registration problem certificate =
  match Reflection_registry.find (Theory.reflections theory) (Ident.of_string registration) with
  | None -> Some "no such registration"
  | Some entry ->
      let procedure = Reflection_registry.procedure entry in
      let target = {goal with w = Kernel.make_application (Reflective.interpretation procedure, problem)} in
      let candidate = {Reflective.problem; certificate; reification = Conversion.reflexive target.w} in
      match Reflective.reconstruct environment procedure candidate target with
      | _ -> None
      | exception Refusal.Refused {reason; _} -> Some reason

let () =
  Native_providers.install ();
  (* A provider generated for other equations is still consulted, but a
     claim it proposes nothing accepted for fails as a stale build, so a
     stale export is caught here, before any search runs. *)
  run "every registration's native provider was generated for its current search" (fun () ->
      let environment = environment () in
      List.iter (fun registration ->
          check_eq (registration ^ ": the provider is current; docs/contributing.md says how to regenerate a stale export")
            ~show:(Option.value ~default:"current") None (Native_search.stale environment ~search:(search registration)))
        ["Optimisation.Network.Reflection.MaxFlow.integer_max_flows";
         "Optimisation.Network.Reflection.MinCostFlow.integer_cost_flows";
         "Optimisation.Network.Reflection.Assignment.integer_assignments";
         "Optimisation.Network.Reflection.Transport.integer_transports";
         "Optimisation.Linear.Reflection.rational_programmes";
         "Optimisation.Integer.Reflection.mixed_programmes";
         "Optimisation.Packing.Reflection.Knapsack.integer_knapsacks";
         "Optimisation.Packing.Reflection.BinPacking.bin_packings";
         "Optimisation.Constraint.Reflection.constraint_models";
         "Optimisation.MaxSAT.Reflection.natural_maxsat";
         "Optimisation.Routing.Reflection.Travelling.travelling_salesmen";
         "Optimisation.Routing.Reflection.VehicleRouting.vehicle_routings"]);
  List.iter (fun (name, registration) ->
      run (name ^ ": the native certificate is the kernel's") (fun () ->
          let environment = environment () in
          let search = search registration and problem = problem name in
          let evaluator = Computation.evaluator environment goal [] in
          let kernel = Syntax.right_side (Kernel.conclusion
              (Computation.evaluate evaluator (Kernel.make_application (search, problem)))) in
          match Native_search.propose ~allowance:Computation.default_limit ~accept:Fun.id environment goal ~search problem with
          | Proposed (native, _) ->
              let grounded t = Syntax.right_side (Kernel.conclusion (Rewrite.ground_dictionaries_conversion environment.algebra.dictionaries t)) in
              let native = grounded native and kernel = grounded kernel in
              (* The kernel may leave a value of a quotient, such as an
                 integer, as the class of a representative, where the native
                 search writes its numeral; the checker then decides both. *)
              let refusals =
                if Kernel.alpha_equal native kernel then []
                else List.filter_map (fun (which, certificate) ->
                    Option.map (fun reason -> Printf.sprintf "the checker refuses the %s certificate: %s" which reason)
                      (refusal environment registration problem certificate))
                    ["native", native; "kernel's", kernel] in
              check_eq (name ^ ": the certificates agree, or the checker accepts both") ~show:(String.concat "; ") [] refusals
          | Unregistered -> check "a provider is registered" false
          | Unavailable reason | Exhausted reason | Refused reason | Stale reason -> check ("the provider proposes a certificate: " ^ reason) false))
    ["classic_problem", "Optimisation.Network.Reflection.MaxFlow.integer_max_flows";
     "shipping_problem", "Optimisation.Network.Reflection.MinCostFlow.integer_cost_flows";
     "task_problem", "Optimisation.Network.Reflection.Assignment.integer_assignments";
     "freight_problem", "Optimisation.Network.Reflection.Transport.integer_transports";
     "diet_problem", "Optimisation.Linear.Reflection.rational_programmes";
     "workshop_problem", "Optimisation.Linear.Reflection.rational_programmes";
     "contradictory_problem", "Optimisation.Linear.Reflection.rational_programmes";
     "unlimited_problem", "Optimisation.Linear.Reflection.rational_programmes";
     "planks_problem", "Optimisation.Integer.Reflection.mixed_programmes";
     "halving_problem", "Optimisation.Integer.Reflection.mixed_programmes";
     "hiking_problem", "Optimisation.Packing.Reflection.Knapsack.integer_knapsacks";
     "classic_knapsack_problem", "Optimisation.Packing.Reflection.Knapsack.integer_knapsacks";
     "uniform_problem", "Optimisation.Packing.Reflection.BinPacking.bin_packings";
     "threshold_problem", "Optimisation.Packing.Reflection.BinPacking.bin_packings";
     "oversized_problem", "Optimisation.Packing.Reflection.BinPacking.bin_packings";
     "schedulable_problem", "Optimisation.Constraint.Reflection.constraint_models";
     "clash_problem", "Optimisation.Constraint.Reflection.constraint_models";
     "shop_problem", "Optimisation.Constraint.Reflection.constraint_models";
     "cover_problem", "Optimisation.MaxSAT.Reflection.natural_maxsat";
     "either_problem", "Optimisation.MaxSAT.Reflection.natural_maxsat";
     "contradiction_problem", "Optimisation.MaxSAT.Reflection.natural_maxsat"];
  List.iter (fun text ->
      run (text ^ ": the native value is the kernel's") (fun () ->
          let environment = environment () in
          let term = Theory.parse_term theory text in
          let evaluator = Computation.evaluator environment goal [] in
          let kernel = Syntax.right_side (Kernel.conclusion (Computation.evaluate evaluator term)) in
          match Native_search.evaluate ~allowance:Computation.default_limit environment goal term with
          | Proposed (native, _) -> check "the values agree" (Kernel.alpha_equal native kernel)
          | Unregistered -> check "a provider is registered" false
          | Unavailable reason | Exhausted reason | Refused reason | Stale reason -> check ("the provider computes a value: " ^ reason) false))
    ["nearest_neighbour 5 towns";
     "improve_tour 10 towns (nearest_neighbour 5 towns)";
     "savings 5 towns town_demand 3";
     "improve_routes 10 towns (savings 5 towns town_demand 3)";
     "held_karp_multipliers 50 5 towns 20"];
  run "reading a function argument through the kernel draws on the allowance" (fun () ->
      let environment = environment () in
      let evaluate text = Native_search.evaluate ~allowance:20000 environment goal (Theory.parse_term theory text) in
      (match evaluate "nearest_neighbour 5 towns" with
       | Proposed _ -> ()
       | Unregistered | Unavailable _ | Exhausted _ | Refused _ | Stale _ -> check "the table's tour is read within the allowance" false);
      match evaluate "nearest_neighbour 5 (λ (i : ℕ) (j : ℕ). towns i j + length (replicate 200 (0 : ℕ)))" with
      | Exhausted reason -> check "the reason names the allowance" (contains reason "allowance of 20000 steps")
      | Proposed _ -> check "the costlier reading stops within the allowance" false
      | Unregistered | Unavailable _ | Refused _ | Stale _ -> check "a provider is registered and reads the term" false);
  run "a search that spends its allowance proposes nothing" (fun () ->
      let environment = environment () in
      let search = search "Optimisation.Linear.Reflection.rational_programmes" in
      match Native_search.propose ~allowance:1 ~accept:Fun.id environment goal ~search (problem "diet_problem") with
      | Exhausted reason -> check "the reason names the allowance" (contains reason "allowance of 1 steps")
      | Proposed _ -> check "the search stops within its allowance" false
      | Unregistered | Unavailable _ | Refused _ | Stale _ -> check "a provider is registered and reads the problem" false);
  (* The kernel's search finds the diet's certificate, so only a method
     that does not fall back to it fails here. *)
  run "a method whose native search spends its allowance fails without the kernel's search" (fun () ->
      let environment = environment () in
      match Reflection_registry.find (Theory.reflections theory) (Ident.of_string "Optimisation.Linear.Reflection.rational_programmes") with
      | None -> check "the registration is visible" false
      | Some entry ->
          let procedure = Reflection_registry.procedure entry in
          let target = Tactics.mk_goal ~bound:World.choice (Kernel.make_application (Reflective.interpretation procedure, problem "diet_problem")) in
          (match Reflective_search.tactic environment [entry] target with
           | _ -> ()
           | exception Refusal.Refused {reason; _} -> check ("the default allowance suffices: " ^ reason) false);
          match Reflective_search.tactic ~work:1 environment [entry] target with
          | _ -> check "the method fails when the native search runs out" false
          | exception Refusal.Refused {reason; _} -> check "the reason names the allowance" (contains reason "allowance of 1 steps"));
  finish ()
