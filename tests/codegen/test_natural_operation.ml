(** Natural operations are bound by the selected presentation's checked laws, not by names. *)
open Graded
open Graded_codegen
open Check
open Kernel
open Syntax
module F = Functional_operation
module N = Natural_operation
let () =
  if not (Array.length Sys.argv = 2 && Sys.argv.(1) = "--bounded-child") then begin
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 600.)
        ~description:"natural source operations" ~program:Sys.executable_name
        ~arguments:["--bounded-child"] () in
    print_string result.output;
    exit (match result.status with Unix.WEXITED code -> code | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> 1)
  end
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let code expected = function
  | Error problems -> List.exists (fun (problem : Problem.t) -> problem.code = expected) problems
  | Ok _ -> false
let definitions = {|
def apply_binary : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ where
  apply_binary operation a b = operation a b

def multiply_callback : ℕ → ℕ → ℕ where
  multiply_callback a b = apply_binary multiply a b

def mix : ℕ → ℕ → ℕ where
  mix a b = a + b ⋅ 12 + a div b + a mod b

def same : ℕ → ℕ → bool where
  same a b = (a == b)

def same_partial : ℕ → (ℕ → bool) where
  same_partial a = equal a

def large : ℕ → ℕ where
  large a = a + 18446744073709551617

def next : ℕ → ℕ where
  next a = Suc (Suc a)

def native_zero : ℕ where
  native_zero = Zero

def native_one : ℕ where
  native_one = Suc Zero

def unit_step : ℕ → ℕ where
  unit_step a = a + 1

def origin : ℕ where
  origin = 0

def twice : (ℕ → ℕ) → ℕ → ℕ where
  twice step a = step (step a)

def shifted : ℕ → ℕ where
  shifted a = twice Suc a

fun count : ℕ → ℕ where
  count Zero = Zero |
  count (Suc n) = Suc (count n)

fun named : ℕ → bool where
  named 0 = True |
  named 2 = True |
  named _ = False

/// The naturals with every law, beyond those the library presentation binds.
native_mapping complete : ℕ where
  arbitrary_precision
  addition natural_addition
  subtraction natural_subtraction
  multiplication natural_multiplication
  equality natural_equality
  comparison natural_comparison
  division natural_division
  numeral natural_numeral
  target rust arbitrary_precision

/// A package without subtraction retains no predecessor operation.
native_mapping without_subtraction : ℕ where
  arbitrary_precision
  addition natural_addition
  multiplication natural_multiplication
  equality natural_equality
  comparison natural_comparison
  division natural_division
  numeral natural_numeral
  target rust arbitrary_precision
|}
let lawful = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "NaturalOperation"
    ({|theory NaturalOperation where
import Arithmetic.Natural.Addition
import Arithmetic.Natural.Basic
open import Arithmetic.Natural.Division
open import Data.Boolean.Basic
import Data.Nat.Equality
open import Foundations.DecidableEquality
open import Language.Extraction.Arithmetic
|} ^ Presentations.imports ^ definitions)
let theory = lawful.theory
let contexts = List.map snd lawful.dependencies
let signature = Theory.signature theory
let select ?(backend = "rust") names = Presentations.mappings ~backend theory names
let presentations = Presentations.[boolean; tuple; natural]
let selected = select presentations
let catalogue = chosen (N.create ~contexts theory selected)
let name term = fst (destruct_constant (fst (strip_applications term)))
let natural = make_variable ("n", nat_type) and other = make_variable ("m", nat_type)
let operation kind = List.find (fun operation -> N.kind operation = kind) (N.operations catalogue)
let called term = match chosen (N.match_call catalogue term) with
  | Some (operation, operands) -> Some (N.kind operation, operands)
  | None -> None
let plan ?(mappings = selected) roots =
  Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts theory roots
let program ?mappings roots = Functional_program.build theory (Plan.functional_selection (plan ?mappings roots))
let item (result : Functional_program.t) constant =
  List.find (fun (item : Functional_program.item) -> String.equal (fst (destruct_constant item.symbol.constant)) constant) result.items
let () =
  run "operation selection composes natural and quotient catalogues" (fun () ->
      let composed = chosen (F.with_quotients ~contexts theory ~mappings:selected [] (F.empty ())) in
      check "quotient composition binds the checked natural catalogue" (N.bound (F.naturals composed));
      check "the selected catalogue validates" (Result.is_ok (F.validate ~contexts theory ~mappings:selected composed));
      let selected_operations = chosen (F.select ~contexts theory ~mappings:selected []) in
      check "direct selection binds the checked natural catalogue" (N.bound (F.naturals selected_operations));
      let changed = select [Presentations.boolean; Presentations.tuple; "NaturalOperation.without_subtraction"] in
      check "changing the natural mapping cannot replace retained evidence"
        (Result.is_error (F.with_quotients ~contexts theory ~mappings:changed [] composed)));
  run "the selected presentation binds the dispatched library operations" (fun () ->
      check "six binary operations and numerals are bound"
        (List.length (N.operations catalogue) = 6 && N.bound catalogue &&
         List.mem N.Subtract (List.map N.kind (N.operations catalogue)) &&
         List.mem N.Compare (List.map N.kind (N.operations catalogue)));
      check "operations are the canonical instance computations"
        (name (N.source (operation N.Add)) = "Prelude.Addition.plus_nat.add"
         && name (N.source (operation N.Multiply)) = "Arithmetic.Natural.Basic.times_nat.multiply"
         && name (N.source (operation N.Equal)) = "Data.Nat.Equality.eq_nat.equal"
         && name (N.source (operation N.Divide_remainder)) = "Arithmetic.Natural.Division.divmod");
      check "each law is a closed intuitionistic theorem about its operation"
        (List.for_all (fun operation -> match N.law operation with
             | Some law -> hypotheses law = [] && World.leq (grade law) (World.intuitionistic)
                 && List.exists (term_equal (N.source operation)) (snd (strip_applications (conclusion law)))
             | None -> false) (N.operations catalogue));
      check "the catalogue revalidates" (Result.is_ok (N.validate ~contexts theory selected catalogue));
      check "without a selected presentation only the constructors are bound"
        (not (N.bound (chosen (N.create ~contexts theory (select Presentations.[boolean; tuple]))))));
  run "subtraction, comparison and the predecessor bind through their laws" (fun () ->
      let mappings = select [Presentations.boolean; Presentations.tuple; "NaturalOperation.complete"] in
      let complete = chosen (N.create ~contexts theory mappings) in
      let bound kind = List.find (fun operation -> N.kind operation = kind) (N.operations complete) in
      check "every binary operation is bound in order" (List.map N.kind (N.operations complete)
          = N.[Add; Subtract; Multiply; Equal; Compare; Divide_remainder]);
      check "the comparison is stated over the bound addition"
        (List.length (N.evidence (bound N.Compare)) > List.length (Option.to_list (N.law (bound N.Compare))));
      let subtract = make_applications (N.source (bound N.Subtract), [natural; other]) in
      check "a subtraction keeps its operand order"
        (match chosen (N.match_call complete subtract) with
         | Some (operation, operands) -> N.kind operation = N.Subtract && operands = [natural; other]
         | None -> false);
      (match N.predecessor complete with
       | Ok predecessor ->
           check "the predecessor takes one operand" (N.kind predecessor = N.Predecessor && N.arity predecessor = 1);
           check "the predecessor subtracts the numeral one"
             (let _, body = destruct_abstraction (N.source predecessor) in
              term_equal (fst (strip_applications body)) (N.source (bound N.Subtract)));
           check "the predecessor carries the subtraction law"
             (Option.equal (fun left right -> compare_thm left right = 0) (N.law predecessor) (N.law (bound N.Subtract)))
       | Error _ -> check "the predecessor is bound" false);
      check "the extended catalogue revalidates" (Result.is_ok (N.validate ~contexts theory mappings complete));
      let without = select Presentations.[boolean; tuple; "NaturalOperation.without_subtraction"] in
      let without = chosen (N.create ~contexts theory without) in
      check "without a subtraction law there is no predecessor" (code Problem.NaturalLaw (N.predecessor without)));
  run "calls are recognised by kernel constructors and bound operations" (fun () ->
      check "zero is the literal 0" (called zero_term = Some (N.Literal "0", []));
      check "the successor keeps its operand" (called (make_successor natural) = Some (N.Successor, [natural]));
      check "addition keeps its operand order"
        (called (make_applications (N.source (operation N.Add), [natural; other])) = Some (N.Add, [natural; other]));
      check "a bare successor, as in a pattern, is not a call"
        (called (fst (strip_applications (make_successor natural))) = None);
      check "a partial addition is refused"
        (code Problem.FunctionalOperationArity (N.match_call catalogue (make_application (N.source (operation N.Add), natural))));
      List.iter (fun operands ->
          let source = N.source (operation N.Multiply) in
          let partial = make_applications (source, operands) in
          check "operation values retain their exact law and operands"
            (match chosen (N.match_call ~allow_partial:true catalogue partial) with
             | Some (matched, found) -> N.kind matched = N.Multiply &&
                 term_equal (N.source matched) source && List.equal term_equal found operands &&
                 List.length (N.evidence matched) > 0
             | None -> false)) [[]; [natural]];
      check "an ordinary constant is not an operation"
        (called (make_constant signature ("NaturalOperation.next", [])) = None));
  run "law-bound natural operations can remain source callbacks" (fun () ->
      let built = plan ["NaturalOperation.multiply_callback"] in
      check "planner retains the checked operation without executing it" (Plan.successful built);
      let recovered = Functional_program.build theory (Plan.functional_selection built) in
      check "callback source correspondence and execution evidence reconstruct"
        (Functional_program.successful recovered && Result.is_ok (Functional_program.validate_execution recovered));
      let body = match (item recovered "NaturalOperation.multiply_callback").definition with
        | Some definition -> definition.code.body | None -> failwith "callback was not lowered" in
      let rec find (expression : Functional_ir.expression) = match expression.node with
        | Operation (operation, operands) when F.kind operation = F.Natural N.Multiply -> operands = []
        | _ -> List.exists find (Functional_ir.children expression) in
      check "the actual multiplication callback keeps its selected operation receipt" (find body));
  run "numerals become decimal literals" (fun () ->
      let body = match (item (program ["NaturalOperation.mix"]) "NaturalOperation.mix").definition with
        | Some definition -> definition.code.body | None -> failwith "mix was not lowered" in
      let rec literals (expression : Functional_ir.expression) = match expression.node with
        | Operation (operation, operands) ->
            (match F.kind operation with F.Natural (N.Literal value) -> [value] | _ -> []) @ List.concat_map literals operands
        | Apply (f, x) -> literals f @ literals x
        | Lambda (_, body) -> literals body
        | Let definition -> literals definition.bound @ literals definition.within
        | Local _ | Global _ | Match _ | Represent _ | Restrict _ | Observe _ | Measure _ | Present _ | Construct _ | Erased _ -> [] in
      check "the numeral 12 is one literal operation" (literals body = ["12"]);
      let large = match (item (program ["NaturalOperation.large"]) "NaturalOperation.large").definition with
        | Some definition -> definition.code.body | None -> failwith "large was not lowered" in
      check "a literal beyond 64 bits keeps its exact decimal value" (literals large = ["18446744073709551617"]);
      let rec numeral (expression : Functional_ir.expression) = match expression.node with
        | Operation (operation, operands) ->
            (match F.kind operation with F.Natural (N.Literal _) -> [F.source operation] | _ -> List.concat_map numeral operands)
        | Apply (f, x) -> numeral f @ numeral x
        | Lambda (_, body) -> numeral body
        | Let definition -> numeral definition.bound @ numeral definition.within
        | Local _ | Global _ | Match _ | Represent _ | Restrict _ | Observe _ | Measure _ | Present _ | Construct _ | Erased _ -> [] in
      let open_numeral = match numeral body with
        | [Application (prefix, binary, _)] -> make_application (prefix, make_variable ("binary", type_of binary))
        | _ -> failwith "mix has one literal application" in
      check "a numeral of an open binary term is refused" (code Problem.NaturalLiteral (N.match_call catalogue open_numeral)));
  run "the literals 0 and 1 are the decimal literals they compute to" (fun () ->
      let bound = N.literals catalogue in
      check "the presentation binds the literals 0 and 1"
        (List.map N.kind bound = [N.Literal "0"; N.Literal "1"]);
      check "each literal's law computes its own source term to its successor form"
        (List.for_all (fun literal -> match N.law literal with
             | Some law -> hypotheses law = [] && term_equal (left_side (conclusion law)) (N.source literal)
                 && List.exists (fun theorem -> compare_thm theorem law = 0) (N.evidence literal)
             | None -> false) bound);
      check "the literal 1 is a class constant, not a constructor term"
        (List.for_all (fun literal -> not (term_equal (N.source literal) (make_successor zero_term))) bound);
      check "each literal's source term is recognised as that literal"
        (List.for_all (fun literal -> called (N.source literal) = Some (N.kind literal, [])) bound);
      check "a nullary natural defined by a constructor numeral is not a literal"
        (called (make_constant signature ("NaturalOperation.native_one", [])) = None);
      check "without a selected presentation no literal is bound"
        (N.literals (chosen (N.create ~contexts theory (select Presentations.[boolean; tuple]))) = []);
      let body constant = match (item (program [constant]) constant).definition with
        | Some definition -> definition.code.body | None -> failwith (constant ^ " was not lowered") in
      let rec literals (expression : Functional_ir.expression) = match expression.node with
        | Operation (operation, operands) ->
            (match F.kind operation with F.Natural (N.Literal value) -> [value] | _ -> []) @ List.concat_map literals operands
        | Apply (f, x) -> literals f @ literals x
        | Lambda (_, body) -> literals body
        | Let definition -> literals definition.bound @ literals definition.within
        | Global _ -> ["global"]
        | Local _ | Match _ | Represent _ | Restrict _ | Observe _ | Measure _ | Present _ | Construct _ | Erased _ -> [] in
      check "the source's 1 is lowered as a literal, not a call" (literals (body "NaturalOperation.unit_step") = ["1"]);
      check "the source's 0 is lowered as a literal, not a call" (literals (body "NaturalOperation.origin") = ["0"]));
  run "natural matches respect the selected presentation" (fun () ->
      let rec natural_match (expression : Functional_ir.expression) =
        (match expression.node with Functional_ir.Match matching -> type_equal matching.scrutinee.ty nat_type | _ -> false) ||
        List.exists natural_match (Functional_ir.children expression) in
      let result = program ["NaturalOperation.count"] in
      check "a source match on a presented natural keeps its source match"
        (match (item result "NaturalOperation.count").definition with
         | Some definition -> natural_match definition.code.body
         | None -> false);
      let without = program ~mappings:(select Presentations.[boolean; tuple; "NaturalOperation.without_subtraction"])
          ["NaturalOperation.count"] in
      check "a match needs the subtraction its predecessor is built from"
        (List.exists (fun (problem : Problem.t) -> problem.code = Problem.IrNaturalMatch) (item without "NaturalOperation.count").problems);
      let callable = program ["NaturalOperation.shifted"] in
      let rec bare (expression : Functional_ir.expression) =
        (match expression.node with
         | Functional_ir.Operation (operation, []) -> F.kind operation = F.Natural N.Successor
         | _ -> false) || List.exists bare (Functional_ir.children expression) in
      check "a bare successor passed as a callable is the successor operation at no operands"
        (match (item callable "NaturalOperation.shifted").definition with
         | Some definition -> bare definition.code.body
         | None -> false);
      let unbound = program ~mappings:Graded_codegen.Mapping.empty ["NaturalOperation.count"] in
      check "without a selected presentation, a natural match retains its registered constructors"
        (match (item unbound "NaturalOperation.count").definition with
         | Some definition -> natural_match definition.code.body
         | None -> false));
  run "a literal pattern's equality test is planned with its definition" (fun () ->
      (* Compiling literal patterns tests the value against each literal by
         the registered equality, which no clause writes: the plan reaches
         the test from the patterns, so the definition needs no other root
         to have planned it. *)
      let result = program ["NaturalOperation.named"] in
      let named = item result "NaturalOperation.named" in
      check "the definition is recovered with every dependency its tests use"
        (Option.is_some named.definition && List.is_empty named.problems);
      check "the equality test is planned"
        (List.exists (fun (item : Functional_program.item) ->
             String.equal (fst (destruct_constant item.symbol.constant)) "Foundations.DecidableEquality.equal")
            result.items));
  run "the laws' results are presented as the package states" (fun () ->
      check "equality needs its Boolean presentation selected"
        (code Problem.NaturalLaw (N.create ~contexts theory (select Presentations.[tuple; natural])));
      check "division needs its tuple presentation selected"
        (code Problem.NaturalLaw (N.create ~contexts theory (select Presentations.[boolean; natural]))));
  run "the actual naive Bayes score retains its natural multiplication callback" (fun () ->
      let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "NaturalBayes" {|theory NaturalBayes where
open import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Algebra
open import Arithmetic.Natural.Basic
open import Arithmetic.Natural.Decision
open import Data.Boolean.Basic
open import Data.List.Basic
open import Language.Extraction.Arithmetic
import Language.Extraction.Mappings.Boolean
import Language.Extraction.Recursion
open import MachineLearning.NaiveBayes.Enumerated

/// Select checked natural operations for the probe.
native_mapping natural : ℕ where
  arbitrary_precision
  addition natural_addition
  subtraction natural_subtraction
  multiplication natural_multiplication
  equality natural_equality
  comparison natural_comparison
  numeral natural_numeral
  target ocaml arbitrary_precision

def natural_binary : list bool → (bool → ℕ) → (bool → bool → bool → ℕ) → (bool → bool) → bool where
  natural_binary features prior likelihood observed = list_predict features prior likelihood observed
|} in
      let mappings = Presentations.mappings ~backend:"ocaml" theory [Presentations.boolean; "NaturalBayes.natural"] in
      let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts theory
          ["NaturalBayes.natural_binary"] in
      check "the exact Bayes dependency plan admits its operation callback" (Plan.successful plan);
      let program = Functional_program.build theory (Plan.functional_selection plan) in
      check "the exact Bayes source correspondence reconstructs" (Functional_program.successful program);
      check "the exact Bayes execution evidence revalidates" (Result.is_ok (Functional_program.validate_execution program));
      let product = List.find (fun (entry : Functional_program.item) ->
          match fst (strip_applications entry.symbol.constant) with
          | Constant (symbol, _) -> symbol.name = "Algebra.BigOperators.List.product"
          | _ -> false) program.items in
      let rec has_callback (expression : Functional_ir.expression) =
        (match expression.node with
         | Operation (operation, []) -> F.kind operation = F.Natural N.Multiply
         | _ -> false) || List.exists has_callback (Functional_ir.children expression) in
      check "the list product retains the selected multiplication callback"
        (match product.definition with Some definition -> has_callback definition.code.body | None -> false);
      let target = List.hd (chosen (Profile.parse (Source.make ~uri:"memory:///natural-bayes.toml" ~version:0 {|version = 1
theories = ["NaturalBayes"]
roots = ["NaturalBayes.natural_binary"]
[targets.ocaml]
profile = "ocaml-5.5-v1"
|}))).targets in
      let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
      check "source callback evidence alone does not authorize a native natural runtime"
        (Option.is_none generated.candidate && List.exists (fun problem ->
            problem.Problem.code = Problem.MappingUnsupported) generated.problems));
  run "natural provider lowers checked operations for both backends" (fun () ->
      List.iter (fun (backend, profile, module_name, type_name) ->
          let profile_text = Printf.sprintf {|version = 1
theories = ["NaturalOperation"]
roots = ["NaturalOperation.large", "NaturalOperation.same", "NaturalOperation.next"]
mappings = ["Language.Extraction.Mappings.Boolean.boolean", "Language.Extraction.Mappings.Product.tuple", "Language.Extraction.Mappings.Natural.natural"]
[targets.test]
profile = %S
[targets.test.natural]
type = [%S, %S]
literal = [%S, "natural_literal"]
small_literal = [%S, "natural_of_small"]
successor = [%S, "successor_natural"]
add = [%S, "add_natural"]
equal = [%S, "equal_natural"]
contract = "Exact unbounded source natural operations with allocation succeeding"
|} profile module_name type_name module_name module_name module_name module_name module_name in
          let parsed = chosen (Profile.parse (Source.make ~uri:"memory:///natural-provider.toml" ~version:0 profile_text)) in
          let original = List.hd parsed.targets in
          let model = Option.get original.natural in
          let obligation = Mapping.obligation model.contract in
          check "the natural model requires a checked presentation"
            (code Problem.MappingNaturalModel (Mapping_configuration.resolve ~backend theory {original with mappings = []}));
          let invalid = {model with contract = {model.contract with statement = ""}} in
          check "the target model requires an external contract"
            (code Problem.MappingNaturalModel (Mapping_configuration.resolve ~backend theory {original with natural = Some invalid}));
          let oversized = {model with contract = {model.contract with statement = String.make 65_537 'x'}} in
          check "the target model contract is bounded"
            (code Problem.MappingNaturalModel (Mapping_configuration.resolve ~backend theory {original with natural = Some oversized}));
          let no_origin = {model with contract = {model.contract with source = None}} in
          check "an unlocated model still requires assembly"
            (not (List.is_empty (Mapping_configuration.pending {original with mappings = []; natural = Some no_origin})));
          let missing_add = {model with operations = List.remove_assoc Natural_model.Add model.operations} in
          let mappings, missing_target = chosen (Mapping_configuration.assemble ~backend theory {original with natural = Some missing_add}) in
          let roots = ["NaturalOperation.large"; "NaturalOperation.same"; "NaturalOperation.next"] in
          let missing_plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts theory roots in
          let missing_result = Generation.build ~registry:Backend.defaults ~target:missing_target theory missing_plan in
          check "a used operation with no target path is refused"
            (not (Generation.successful missing_result) && List.exists (fun (problem : Problem.t) ->
                problem.code = Problem.MappingNaturalOperation) missing_result.problems);
          let mappings, target = chosen (Mapping_configuration.assemble ~backend theory original) in
          let roots = ["NaturalOperation.large"; "NaturalOperation.same"; "NaturalOperation.next"; "NaturalOperation.native_zero"] in
          let module J = Graded_wire.Json in
          let entry = List.find (fun entry -> J.member "provider" entry = J.String "checked-natural-presentation")
              (J.as_array (J.member "entries" (Mapping.json mappings))) in
          let metadata = J.member "metadata" entry in
          let contract = J.member "contract" (J.member "model" metadata) in
          check "structured metadata retains backend, target paths and contract provenance"
            (J.member "backend" metadata = J.String backend &&
             J.member "type" (J.member "model" metadata) = J.Array [J.String module_name; J.String type_name] &&
             J.member "source" contract <> J.Null && J.member "evidence" contract = J.String "external-contract" &&
             List.exists (fun item -> J.member "role" item = J.String "add" &&
                 J.member "path" item = J.Array [J.String module_name; J.String "add_natural"])
               (J.as_array (J.member "operations" (J.member "model" metadata))));
          let override source_name = {Profile.source_name; name = None; file = None; modules = None;
              visibility = None; generic = false; constructors = []; form = Variant;
              source = Option.get model.contract.source} in
          let incompatible_bool = {target with datatypes = [override "bool"]} in
          let boolean_plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts theory roots in
          let boolean_result = Generation.build ~registry:Backend.defaults ~target:incompatible_bool theory boolean_plan in
          check "a custom Boolean layout is refused for native comparison"
            (not (Generation.successful boolean_result) && List.exists (fun (problem : Problem.t) ->
                problem.code = Problem.MappingNaturalResult) boolean_result.problems);
          let partial_plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts theory
              ["NaturalOperation.same_partial"] in
          let partial_result = Generation.build ~registry:Backend.defaults ~target:incompatible_bool theory partial_plan in
          check "a comparison callback still requires the selected native Boolean layout"
            (not (Generation.successful partial_result) && List.exists (fun (problem : Problem.t) ->
                problem.code = Problem.MappingNaturalResult) partial_result.problems);
          let division_model = {model with operations = (Natural_model.Multiply, [module_name; "multiply_natural"]) ::
              (Divide_remainder, [module_name; "divide_remainder_natural"]) :: model.operations} in
          let division_mappings, division_target = chosen (Mapping_configuration.assemble ~backend theory
              {original with natural = Some division_model}) in
          let division_target = {division_target with datatypes = [override "ℕ × ℕ"]} in
          let division_plan = Plan.build ~mappings:division_mappings ~registry:Backend.defaults ~profile ~contexts theory ["NaturalOperation.mix"] in
          let division_result = Generation.build ~registry:Backend.defaults ~target:division_target theory division_plan in
          check "a custom pair layout is refused for native division"
            (not (Generation.successful division_result) && List.exists (fun (problem : Problem.t) ->
                problem.code = Problem.MappingNaturalResult) division_result.problems);
          let division_result = Generation.build ~registry:Backend.defaults
              ~target:{division_target with datatypes = []} theory division_plan in
          if not (Generation.successful division_result) then failwith (String.concat "\n" (List.map Problem.text division_result.problems));
          let division_candidate = Option.get division_result.candidate in
          if backend = "rust" then Native_client.exact_rust ~client:{|
fn main() {
    let n = graded_rational::natural_literal;
    assert_eq!(mix(n("12"), n("5")), n("76"));
    assert_eq!(mix(n("12"), n("0")), n("24"));
}|} division_candidate else begin
            let source = List.find (fun (artifact : Native.artifact) -> artifact.role = Source) division_candidate.artifacts in
            let unit_name = String.capitalize_ascii (Filename.chop_extension (Filename.basename source.path)) in
            Native_client.exact_ocaml ~client:("open " ^ unit_name ^ "\n" ^ {|
let n = Graded_rational.natural_literal
let () =
  assert (Graded_rational.equal_natural (mix (n "12") (n "5")) (n "76"));
  assert (Graded_rational.equal_natural (mix (n "12") (n "0")) (n "24"))
|}) division_candidate
          end;
          let mismatched = chosen (Mapping.make_entries (List.map (fun entry ->
              match Mapping_natural.project entry with
              | None -> entry
              | Some view ->
                  let source = Mapping_natural.entry view in
                  let other = List.find (fun (target : Native_natural_package.target) -> target.backend <> backend) source.targets in
                  Mapping_natural.pack ~model source other) (Mapping.entries mappings))) in
          let mismatched_plan = Plan.build ~mappings:mismatched ~registry:Backend.defaults ~profile ~contexts theory roots in
          let mismatch = Generation.build ~registry:Backend.defaults ~target theory mismatched_plan in
          check "the backend rejects a presentation admitted for another target"
            (not (Generation.successful mismatch) && List.exists (fun (problem : Problem.t) ->
                problem.code = Problem.MappingBackend) mismatch.problems);
          List.iter (fun wrong_kind ->
              let wrong_entries = List.map (fun entry -> match Mapping_presentation.project entry with
                  | Some view when Native_datatype_package.kind (Mapping_presentation.entry view).presentation = wrong_kind ->
                      let source = Mapping_presentation.entry view in
                      let other = List.find (fun (target : Native_datatype_package.target) -> target.backend <> backend) source.targets in
                      Mapping_presentation.pack source other
                  | _ -> entry) (Mapping.entries mappings) in
              let wrong = chosen (Mapping.make_entries wrong_entries) in
              let wrong_plan = Plan.build ~mappings:wrong ~registry:Backend.defaults ~profile ~contexts theory roots in
              let result = Generation.build ~registry:Backend.defaults ~target theory wrong_plan in
              check ("the backend rejects a " ^ wrong_kind ^ " presentation admitted for another target")
                (not (Generation.successful result) && List.exists (fun (problem : Problem.t) ->
                    problem.code = Problem.MappingBackend) result.problems)) ["boolean"; "tuple"];
          let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts theory roots in
          if not (Plan.successful plan) then failwith (Plan.text plan);
          let result = Generation.build ~registry:Backend.defaults ~target theory plan in
          if not (Generation.successful result) then failwith (String.concat "\n" (List.map Problem.text result.problems));
          let candidate = Option.get result.candidate in
          check "target model obligation is retained" (List.mem obligation candidate.assumptions);
          (* A literal within the native integer range is not parsed from its
             digits; a larger one is. *)
          let source = (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents in
          check "a small literal is passed as a native integer"
            (contains source (if backend = "rust" then "natural_of_small(0)" else "natural_of_small 0"));
          check "a literal beyond the native integer range is parsed from its digits"
            (contains source "\"18446744073709551617\"");
          if backend = "rust" then
            check "a Rust natural test borrows its operands" (contains source "equal_natural(&a, &b)");
          if backend = "rust" then Native_client.exact_rust ~client:{|
fn main() {
    let n = graded_rational::natural_literal("10000000000000000000000000000000000000000");
    let expected = graded_rational::natural_literal("10000000000000000000018446744073709551617");
    assert_eq!(large(n.clone()), expected);
    assert!(same(n.clone(), n.clone()));
    assert_eq!(next(n.clone()), graded_rational::add_natural(n, graded_rational::natural_literal("2")));
    assert_eq!(native_zero(), graded_rational::natural_literal("0"));
}|} candidate else begin
            let source = List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts in
            let unit_name = String.capitalize_ascii (Filename.chop_extension (Filename.basename source.path)) in
            Native_client.exact_ocaml ~client:("open " ^ unit_name ^ "\n" ^ {|
let n = Graded_rational.natural_literal "10000000000000000000000000000000000000000"
let expected = Graded_rational.natural_literal "10000000000000000000018446744073709551617"
let () =
  assert (Graded_rational.equal_natural (large n) expected);
  assert (same n n);
  assert (Graded_rational.equal_natural (next n)
    (Graded_rational.add_natural n (Graded_rational.natural_literal "2")))
|}) candidate
          end)
        ["ocaml", Compatibility.ocaml.id, "Graded_rational", "natural";
         "rust", Compatibility.rust.id, "graded_rational", "Natural"]);
  finish ()
