(** Source references bind actual selected equations, not operation spellings. *)
open Graded
open Graded_codegen
open Check
open Kernel
open Syntax
module A = Natural_reference.Addition
module S = Source_addition_reference

(* Bound the complete fixture load as well as the assertions, using the same
   owned-child cleanup mechanism as native-codegen tests. *)
let () =
  if not (Array.length Sys.argv = 2 && Sys.argv.(1) = "--bounded-child") then begin
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 120.)
        ~description:"selected source addition reference tests"
        ~program:Sys.executable_name ~arguments:["--bounded-child"] () in
    print_string result.output;
    exit (match result.status with Unix.WEXITED code -> code | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> 1)
  end

let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let foundation = Foundation.create (Bootstrap.create ())
let text = {|theory SourceAddition where
import Arithmetic.Natural.Addition
open import Language.Extraction.NaturalEvaluation
open import Language.Extraction.BitVector
def sum : ℕ → ℕ → ℕ where
  sum first second = Prelude.Addition.plus_nat.add first second
def swapped : ℕ → ℕ → ℕ where
  swapped first second = Prelude.Addition.plus_nat.add second first
def repeated : ℕ → ℕ → ℕ where
  repeated first second = Prelude.Addition.plus_nat.add first first
def indirect : ℕ → ℕ → ℕ where indirect first second = sum first second
def named_alias : ℕ → ℕ → ℕ where named_alias = Prelude.Addition.plus_nat.add
def unary : ℕ → ℕ where unary first = first
fun patterned : ℕ → ℕ → ℕ where
  patterned Zero second = second |
  patterned (Suc first) second = Suc (patterned first second)
|}
let loaded = Library_fixture.load_text foundation "SourceAddition" text
let theory = loaded.theory
let contexts = List.map snd loaded.dependencies
let constant theory name = make_constant (Theory.signature theory) ("SourceAddition." ^ name, [])
let certificate = Theory.fact theory (Ident.of_string "Language.Extraction.BitVector.natural_arithmetic_model")
let evaluation =
  let fact = Theory.fact theory (Ident.of_string "Language.Extraction.NaturalEvaluation.add_evaluates_model") in
  {Native_natural_model.fact = fact.name; theorem = List.hd fact.theorems; origin = None}
let model = Native_natural_model.make ~evaluation (Theory.signature theory)
    {fact = certificate.name; theorem = List.hd certificate.theorems; origin = List.nth_opt certificate.origins 0}
let reference = chosen (A.create theory ~model)
let sum = constant theory "sum"
let create ?world ?implementations constant = S.create ?world ?implementations ~contexts theory ~reference constant
let selection ?world ?implementations () = Source_selection.create ?world ?implementations ~contexts theory
let bundle ?(constant = sum) ~name ~origin equations =
  let entry = chosen (Equation_bundle.entry (Theory.signature theory) ~constant ~equations ~origin) in
  chosen (Equation_bundle.make ~name [entry]) |> fun bundle -> chosen (Equation_bundle.select [bundle])

let () =
  run "selected source addition derives the actual finite evaluation rule" (fun () ->
      let receipt = chosen (create sum) in
      let first = make_variable ("first", nat_type) and second = make_variable ("second", nat_type) in
      let expected = make_applications (A.relation reference,
          [first; second; make_applications (sum, [first; second])]) in
      check "actual source endpoints and input order"
        (alpha_equal (conclusion (Logic.specialise_list [first; second] (S.rule receipt))) expected);
      check "receipt retains actual source choice, model and world"
        (term_equal (S.source receipt).constant sum && S.reference receipt == reference
         && World.equal (S.world receipt) World.intuitionistic);
      check "all retained evidence is closed, current and constructive"
        (List.for_all (fun proof -> hypotheses proof = [] && context proof = []
            && Signature.admits (Theory.signature theory) proof && World.leq (grade proof) World.intuitionistic)
            (S.evidence receipt));
      check "original selection and derived evidence revalidate"
        (S.validate ~contexts theory receipt = Ok ()));
  run "same type or mathematically related bodies are not the selected operation" (fun () ->
      List.iter (fun name -> check name (Result.is_error (create (constant theory name))))
        ["swapped"; "repeated"; "indirect"; "unary"; "patterned"]);
  run "default addition aliases retain their exact original choice and eta proof" (fun () ->
      (* The model's addition is the plus instance's own recursive method:
         its pattern equations are no alias of itself. *)
      let actual = make_constant (Theory.signature theory) ("Prelude.Addition.plus_nat.add", []) in
      check "the model addition's own pattern equations are not an addition alias"
        (match create actual with
         | Ok _ -> false
         | Error problems -> List.exists (fun (problem : Problem.t) -> problem.code = Problem.ReferenceSourceAddition
             && problem.message = "source addition requires exactly one selected equation") problems);
      List.iter (fun alias ->
          let original = chosen (Source_selection.resolve (selection ()) alias) in
          let receipt = chosen (create alias) in
          check "actual selected point-free source is retained"
            (List.equal (fun first second -> compare_thm first second = 0)
                original.equations (S.source receipt).equations);
          check "default alias retains checked saturated equations"
            (Option.fold ~none:false ~some:(fun proof ->
                 List.for_all closed_constructive (Source_normalisation.entry proof).equations)
               (S.normalisation receipt));
          check "original default choice revalidates" (S.validate ~contexts theory receipt = Ok ());
          let explicit = bundle ~constant:alias ~name:"explicit-point-free" ~origin:original.origin original.equations in
          check "explicit point-free choice is never transformed"
            (Result.is_error (create ~implementations:explicit alias));
          check "explicit choice cannot reuse a default alias receipt"
            (Result.is_error (S.validate ~contexts ~implementations:explicit theory receipt)))
        [constant theory "named_alias"]);
  run "original self-use cannot borrow the arithmetic model's denotation proof" (fun () ->
      let addition = Native_natural_model.addition model in
      let original = chosen (Source_selection.resolve (selection ()) addition) in
      let self = bundle ~constant:addition ~name:"model-reflexive" ~origin:original.origin [Conversion.reflexive addition] in
      check "model addition with a reflexive selected program refuses"
        (Result.is_error (create ~implementations:self addition));
      let original = chosen (Source_selection.resolve (selection ()) sum) in
      let variables, equation = Logic.specialise_all_variables [] (List.hd original.equations) in
      let left, right = destruct_equation (conclusion equation) in
      let unused = variant (conclusion equation :: variables) (make_variable ("unused", nat_type)) in
      let trap = make_application (make_abstraction (unused, right), left) in
      let equation = transitivity equation (Conversion.sym (Conversion.beta_conversion trap))
          |> Logic.generalise_list variables in
      let implementations = bundle ~name:"strict-trap" ~origin:original.origin [equation] in
      match create ~implementations sum with
      | Ok _ -> failwith "original strict self-call acquired a finite addition reference"
      | Error problems -> check "self-use is rejected before beta can erase it"
          (List.exists (fun (problem : Problem.t) -> problem.code = Problem.ReferenceSourceAddition
              && problem.message = "original source addition body refers to its own declaration") problems));
  run "explicit choices never fall back and retain exact provenance" (fun () ->
      let original = chosen (Source_selection.resolve (selection ()) sum) in
      let origin = {original.origin with label = "explicit reference implementation"} in
      let explicit = bundle ~name:"chosen" ~origin original.equations in
      let receipt = chosen (create ~implementations:explicit sum) in
      check "explicit bundle survives"
        (match (S.source receipt).implementation with Some ("chosen", _) -> true | _ -> false);
      check "same explicit choice validates" (S.validate ~contexts ~implementations:explicit theory receipt = Ok ());
      check "default cannot replace the retained explicit choice"
        (Result.is_error (S.validate ~contexts theory receipt));
      let other = bundle ~name:"other" ~origin original.equations in
      check "equal equations in another bundle cannot replace provenance"
        (Result.is_error (S.validate ~contexts ~implementations:other theory receipt));
      let first = make_variable ("a", nat_type) and second = make_variable ("b", nat_type) in
      let cyclic = Conversion.reflexive (make_applications (sum, [first; second]))
          |> Logic.generalise_list [first; second] in
      let refused = bundle ~name:"cyclic" ~origin [cyclic] in
      match create ~implementations:refused sum with
      | Ok _ -> failwith "a cyclic selected equation fell back to the declaration body"
      | Error problems ->
          check "body refusal has the operation diagnostic and selected location"
            (List.exists (fun (problem : Problem.t) -> problem.code = Problem.ReferenceSourceAddition
                && problem.primary = origin.source) problems));
  run "source references preserve worlds and nominal signature identity" (fun () ->
      let original = chosen (Source_selection.resolve (selection ()) sum) in
      let higher = bundle ~name:"classical" ~origin:original.origin
          (List.map (lift (World.classical)) original.equations) in
      check "higher selected equations refuse in I" (Result.is_error (create ~implementations:higher sum));
      let receipt = chosen (create ~world:World.classical ~implementations:higher sum) in
      check "higher receipt validates in its own world"
        (S.validate ~contexts ~world:World.classical ~implementations:higher theory receipt = Ok ());
      check "higher receipt cannot enter the default world"
        (Result.is_error (S.validate ~contexts ~implementations:higher theory receipt));
      let constructive = chosen (create sum) in
      check "even a stronger requested world is an explicit new receipt"
        (Result.is_error (S.validate ~contexts ~world:World.classical theory constructive));
      check "unavailable declarations refuse" (Result.is_error (S.validate foundation constructive));
      let foreign = Library_fixture.load_text foundation "SourceAddition" text in
      check "same written declaration in a foreign theory refuses"
        (Result.is_error (S.validate ~contexts:(List.map snd foreign.dependencies) foreign.theory constructive)));
  run "reference reconstruction uses the shared allowance and cancellation" (fun () ->
      let receipt = chosen (create sum) in
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      Search_control.step control;
      check "precharged budget is not restarted" (try
          ignore (S.validate ~control ~contexts theory receipt); false
        with Search_control.Resource_limit _ -> true);
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      cancelled := true;
      check "cancellation stays distinct from refusal" (try
          ignore (S.create ~control ~contexts theory ~reference sum); false
        with Search_control.Cancelled -> true));
  finish ()
