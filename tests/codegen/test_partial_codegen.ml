(** Partial functions exported as general recursion. *)
open Graded
open Graded_codegen
open Check

let theory, _contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "PartialClient" {|theory PartialClient where
open import Arithmetic.Natural.Basic
open import Language.Extraction.Recursion

/// Count down by two, which never ends from an odd number.
partial fun halve : ℕ → ℕ where
  halve Zero = Zero |
  halve (Suc (Suc n)) = Suc (halve n) |
  halve (Suc Zero) = halve (Suc Zero)

/// Halve by structural recursion, rounding down.
fun floor_half : ℕ → ℕ where
  floor_half Zero = Zero |
  floor_half (Suc Zero) = Zero |
  floor_half (Suc (Suc n)) = Suc (floor_half n)
|}

let constant name = Kernel.make_constant (Theory.signature theory) ("PartialClient." ^ name, [])

let name term = match term with
  | Kernel.Constant (symbol, _) -> symbol.name
  | _ -> "(not a constant)"

let () =
  run "a partial function is admitted on its published laws" (fun () ->
      match Functional_recursion.partial theory (constant "halve") with
      | Ok partial ->
          check_eq "the step is the package's" ~show:Fun.id "PartialClient.halve.step" (name partial.step);
          check_eq "the graph is the package's" ~show:Fun.id "PartialClient.halve.graph" (name partial.graph);
          check "the evidence is intuitionistic"
            (List.for_all (fun theorem -> World.leq (Kernel.grade theorem) World.intuitionistic)
               [ partial.definition; partial.step_definition; partial.convergence; partial.unfold ])
      | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)));
  run "a terminating function is not a partial one" (fun () ->
      match Functional_recursion.partial theory (constant "floor_half") with
      | Ok _ -> check "floor_half is refused" false
      | Error problems ->
          check "the refusal is a partial recursion diagnostic"
            (problems <> [] && List.for_all (fun (problem : Problem.t) -> problem.code = Problem.RecursionPartial) problems));
  finish ()
