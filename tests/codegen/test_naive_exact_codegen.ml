(** Probe exact arithmetic and native collections for the real Naive Bayes score. *)
open Graded
open Graded_codegen
open Check
let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "ExactBayes" {|theory ExactBayes where
open import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Algebra
open import Arithmetic.Natural.Basic
open import Arithmetic.Natural.Decision
open import Data.Boolean.Basic
open import Data.List.Basic
import Language.Extraction.Mappings.Boolean
import Language.Extraction.Mappings.List
import Language.Extraction.Mappings.Natural
import Language.Extraction.Mappings.Product
import Language.Extraction.Recursion
open import MachineLearning.NaiveBayes.Enumerated

def apply_twice : (ℕ → ℕ) → ℕ → ℕ where apply_twice f x = f (f x)
def multiply_twice : ℕ → ℕ → ℕ where multiply_twice factor value = apply_twice (multiply factor) value
def multiply_partial : ℕ → (ℕ → ℕ) where multiply_partial factor = multiply factor
def multiply_with : (ℕ → ℕ) → ℕ → ℕ where
  multiply_with compute value = apply_twice (multiply (compute value)) value
def scale_list : ℕ → list ℕ → list ℕ where
  scale_list factor values = map (multiply factor) values
def add_products : ℕ → ℕ → ℕ → ℕ → ℕ where
  add_products a b c d = multiply a b + multiply c d
|}
let root = "MachineLearning.NaiveBayes.Enumerated.list_predict : Data.List.Basic.list Data.Boolean.Basic.bool → (Data.Boolean.Basic.bool → ℕ) → (Data.Boolean.Basic.bool → Data.Boolean.Basic.bool → Data.Boolean.Basic.bool → ℕ) → (Data.Boolean.Basic.bool → Data.Boolean.Basic.bool) → Data.Boolean.Basic.bool"
let roots = [root; "ExactBayes.multiply_twice"; "ExactBayes.multiply_partial";
             "ExactBayes.multiply_with"; "ExactBayes.scale_list"; "ExactBayes.add_products"]

let candidate ?(missing_multiply = false) backend =
  let profile, module_name, type_name = if backend = "rust" then Compatibility.rust.id, "graded_rational", "Natural"
    else Compatibility.ocaml.id, "Graded_rational", "natural" in
  let text = Printf.sprintf {|version = 1
theories = ["ExactBayes"]
roots = ["%s", "ExactBayes.multiply_twice", "ExactBayes.multiply_partial", "ExactBayes.multiply_with", "ExactBayes.scale_list", "ExactBayes.add_products"]
mappings = ["Language.Extraction.Mappings.Boolean.boolean", "Language.Extraction.Mappings.Product.tuple", "Language.Extraction.Mappings.Natural.natural", "Language.Extraction.Mappings.List.list"]
[targets.test]
profile = %S
[targets.test.natural]
type = [%S, %S]
literal = [%S, "natural_literal"]
successor = [%S, "successor_natural"]
predecessor = [%S, "predecessor_natural"]
add = [%S, "add_natural"]
subtract = [%S, "subtract_natural"]
multiply = [%S, "multiply_natural"]
equal = [%S, "equal_natural"]
compare = [%S, "less_equal_natural"]
divrem = [%S, "divide_remainder_natural"]
contract = "Exact unbounded naturals under the documented runtime contract"
|} root profile module_name type_name module_name module_name module_name module_name module_name module_name module_name module_name module_name in
  let config = chosen (Profile.parse (Source.make ~uri:"memory:///exact-bayes.toml" ~version:0 text)) in
  let selected_target = List.hd config.targets in
  let selected_target = if missing_multiply then
      let model = Option.get selected_target.natural in
      {selected_target with natural = Some {model with operations = List.remove_assoc Natural_model.Multiply model.operations}}
    else selected_target in
  let obligation = Mapping.obligation (Option.get selected_target.natural).contract in
  let mappings, target = chosen (Mapping_configuration.assemble ~backend theory selected_target) in
  let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts theory
      roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
  if missing_multiply then begin
    check "a selected operation callback needs an explicit runtime role"
      (not (Generation.successful generated) && List.exists (fun problem ->
          problem.Problem.code = Problem.MappingNaturalOperation) generated.problems);
    None
  end else begin
  if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.problems));
  let program = Option.get generated.functional in
  check "the actual source execution evidence revalidates" (Result.is_ok (Functional_program.validate_execution program));
  let candidate = Option.get generated.candidate in
  check "the native natural runtime obligation is retained" (List.mem obligation candidate.assumptions);
  Some candidate
  end
let () =
  run "actual naive Bayes uses native exact naturals and lists" (fun () ->
      let ocaml = Option.get (candidate "ocaml") in
      let source = List.find (fun (artifact : Native.artifact) -> artifact.role = Source) ocaml.artifacts in
      check "nested fold callbacks use one curried lambda" (contains source.contents "fun x a ->");
      check "fold helper receives already-bound functions directly"
        (contains source.contents "Fold.List.fold Graded_rational.multiply_natural");
      check "the last computed comparison operand stays at the call"
        (contains source.contents "Graded_rational.less_equal_natural operand (weights true)");
      check "a computed operand is named for the operation that computes it"
        (contains source.contents "let multiply_natural = Graded_rational.multiply_natural");
      Native_client.exact_ocaml ~client:{|open Graded
open ExactBayes
open MachineLearning.NaiveBayes.Enumerated
let n = Graded_rational.natural_literal
let one = n "1"
let two = n "2"
let three = n "3"
let likelihood label feature _ = if label && feature then three else if not label && not feature then two else one
let () =
  assert (list_predict_nat [false; true] (fun _ -> one) likelihood Fun.id);
  assert (not (list_predict_nat [false; true] (fun _ -> one) (fun l f o -> likelihood (not l) f o) Fun.id));
  assert (list_predict_nat [false; true] (fun _ -> one) (fun _ _ _ -> one) Fun.id);
  assert (not (list_predict_nat [] (fun l -> if l then one else two) likelihood Fun.id));
  assert (not (list_predict_nat [false; false; true] (fun _ -> one) likelihood Fun.id));
  assert (list_predict_nat [] (fun l -> if l then n "18446744073709551617" else one) likelihood Fun.id);
  let decisions = ref [] in
  let prior label = decisions := !decisions @ [label]; one in
  assert (list_predict_nat [] prior likelihood Fun.id);
  assert (!decisions = [false; true]);
  assert (Graded_rational.equal_natural (multiply_twice three two) (n "18"));
  let times_three = multiply_partial three in
  assert (Graded_rational.equal_natural (times_three two) (n "6"));
  assert (Graded_rational.equal_natural (times_three three) (n "9"));
  let calls = ref 0 in
  assert (Graded_rational.equal_natural (multiply_with (fun _ -> incr calls; three) two) (n "18"));
  assert (!calls = 1);
  assert (Stdlib.List.for_all2 Graded_rational.equal_natural
    (scale_list three [two; three]) [n "6"; n "9"])
|} ocaml;
      let rust = Option.get (candidate "rust") in
      let source = List.find (fun (artifact : Native.artifact) -> artifact.role = Source) rust.artifacts in
      check "the selected library right fold is iterative" (contains source.contents ".into_iter().rev().fold(");
      Native_client.exact_rust ~client:{|use exact_bayes::*;
use machine_learning::naive_bayes::enumerated::*;
fn n(s: &str) -> graded_rational::Natural { graded_rational::natural_literal(s) }
fn one() -> graded_rational::Natural { n("1") }
fn likelihood(label: bool, feature: bool, _: bool) -> graded_rational::Natural {
  if label && feature { n("3") } else if !label && !feature { n("2") } else { one() }
}
fn main() {
  assert!(list_predict_nat(std::collections::VecDeque::from([false, true]), |_| one(), likelihood, |x| x));
  assert!(!list_predict_nat(std::collections::VecDeque::from([false, true]), |_| one(), |l, f, o| likelihood(!l, f, o), |x| x));
  assert!(list_predict_nat(std::collections::VecDeque::from([false, true]), |_| one(), |_, _, _| one(), |x| x));
  assert!(!list_predict_nat(std::collections::VecDeque::new(), |l| if l { one() } else { n("2") }, likelihood, |x| x));
  assert!(!list_predict_nat(std::collections::VecDeque::from([false, false, true]), |_| one(), likelihood, |x| x));
  assert!(list_predict_nat(std::collections::VecDeque::new(), |l| if l { n("18446744073709551617") } else { one() }, likelihood, |x| x));
  assert!(list_predict_nat(std::iter::repeat_n(false, 100_000).collect(), |_| one(), |_, _, _| one(), |x| x));
  assert_eq!(multiply_twice(n("3"), n("2")), n("18"));
  let times_three = multiply_partial(n("3"));
  assert_eq!(times_three(n("2")), n("6"));
  assert_eq!(times_three(n("3")), n("9"));
  let calls = std::cell::Cell::new(0);
  assert_eq!(multiply_with(|_| { calls.set(calls.get() + 1); n("3") }, n("2")), n("18"));
  assert_eq!(calls.get(), 1);
  assert_eq!(scale_list(n("3"), std::collections::VecDeque::from([n("2"), n("3")])),
    std::collections::VecDeque::from([n("6"), n("9")]));
}|} rust;
      ignore (candidate ~missing_multiply:true "rust"));
  finish ()
