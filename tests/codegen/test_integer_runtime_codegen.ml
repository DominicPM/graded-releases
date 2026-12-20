(** Integer quotient operations generated through their checked representative
    laws and executed against both arbitrary-precision runtimes. *)
open Graded
open Graded_codegen
open Check

let fixture = {|theory IntegerRuntimeProbe where
open import Arithmetic.Integer.Absolute as IntegerAbsolute
open import Arithmetic.Integer.Basic as Integer
open import Arithmetic.Integer.Division as IntegerDivision
open import Arithmetic.Integer.Equality as IntegerEquality
open import Arithmetic.Integer.Floored as IntegerFloored
open import Arithmetic.Integer.Order as IntegerOrder
open import Arithmetic.Integer.Representative
open import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Algebra
open import Arithmetic.Natural.Basic
open import Arithmetic.Natural.Decision
open import Data.Boolean.Basic
open import Data.Product.Basic
open import Function.Basic
import Language.Extraction.Mappings.Boolean
import Language.Extraction.Mappings.Natural
import Language.Extraction.Mappings.Product
import Language.Extraction.Recursion

def compute_zero : ℤ where
  compute_zero = Integer.zero_int.zero_value

def compute_one : ℤ where
  compute_one = Integer.one_int.one_value

def compute_negate : ℤ → ℤ where
  compute_negate x = Integer.negation x

def compute_add : ℤ → ℤ → ℤ where
  compute_add x y = Integer.addition x y

def compute_multiply : ℤ → ℤ → ℤ where
  compute_multiply x y = Integer.multiplication x y

def compute_embed : ℕ → ℤ where
  compute_embed x = IntegerOrder.of_nat x

def compute_at_most : ℤ → ℤ → bool where
  compute_at_most x y = IntegerOrder.at_most x y

def compute_equal : ℤ → ℤ → bool where
  compute_equal x y = IntegerEquality.equality_test x y

def compute_magnitude : ℤ → ℕ where
  compute_magnitude x = IntegerAbsolute.magnitude x

def compute_euclidean_quotient : ℤ → ℤ → ℤ where
  compute_euclidean_quotient x y = IntegerDivision.euclidean_quotient x y

def compute_euclidean_remainder : ℤ → ℤ → ℤ where
  compute_euclidean_remainder x y = IntegerDivision.modulo_int.remainder x y

def compute_floored_quotient : ℤ → ℤ → ℤ where
  compute_floored_quotient x y = IntegerFloored.floored_quotient x y

def compute_floored_remainder : ℤ → ℤ → ℤ where
  compute_floored_remainder x y = IntegerFloored.floored_remainder x y

/// Negation, computed at each level by applying the callable of the level
/// below twice before returning it: the levels below are computed once
/// each where the callable each level returns is computed once, and
/// exponentially often were it computed again at every application.
fun compute_tower : ℕ → ℤ → ℤ where
  compute_tower Zero = compute_negate |
  compute_tower (Suc n) =
    (let f = compute_tower n in
     if compute_equal (f compute_zero) (f compute_one) then f else f)
|}

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let contains text part =
  let rec find index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || find (index + 1)) in
  find 0

let roots = [
  "compute_zero"; "compute_one"; "compute_negate"; "compute_add";
  "compute_multiply"; "compute_embed"; "compute_at_most"; "compute_equal";
  "compute_magnitude"; "compute_euclidean_quotient";
  "compute_euclidean_remainder"; "compute_floored_quotient";
  "compute_floored_remainder"]

let layout roots = String.concat "" (List.map (fun root -> Printf.sprintf
    "[targets.test.symbols.\"IntegerRuntimeProbe.%s\"]\nname = %S\nmodules = []\n"
    root root) roots)

let configuration ?(roots = roots) backend =
  let rust = backend = "rust" in
  let profile, runtime, integer, natural, embedding =
    if rust then Compatibility.rust.id, "graded_rational", "Integer", "Natural", "natural_to_integer"
    else Compatibility.ocaml.id, "Graded_rational", "integer", "natural", "integer_of_natural" in
  let text = Printf.sprintf {|version = 1
max_steps = 20000000
theories = ["IntegerRuntimeProbe"]
roots = [%s]
mappings = ["Language.Extraction.Mappings.Boolean.boolean", "Language.Extraction.Mappings.Natural.natural", "Language.Extraction.Mappings.Product.tuple"]
[targets.test]
profile = %S
[targets.test.natural]
type = [%S, %S]
literal = [%S, "natural_literal"]
small_literal = [%S, "natural_of_small"]
successor = [%S, "successor_natural"]
predecessor = [%S, "predecessor_natural"]
add = [%S, "add_natural"]
subtract = [%S, "subtract_natural"]
multiply = [%S, "multiply_natural"]
equal = [%S, "equal_natural"]
compare = [%S, "less_equal_natural"]
divrem = [%S, "divide_remainder_natural"]
index = [%S, "natural_index"]
of_index = [%S, "natural_of_index"]
contract = "Exact unbounded naturals under the documented runtime contract"
%s%s|}
      (String.concat ", " (List.map (fun root -> Printf.sprintf "%S" ("IntegerRuntimeProbe." ^ root)) roots))
      profile runtime natural runtime runtime runtime runtime runtime runtime
      runtime runtime runtime runtime runtime runtime
      (Solver_exports.integer_tables ~constants:(not rust) ~natural_embedding:embedding runtime integer)
      (layout roots) in
  chosen (Profile.parse (Source.make ~uri:("memory:///integer-" ^ backend ^ ".toml") ~version:0 text))

let generate ?(roots = roots) (loaded : Theory_loader.entry) backend =
  let theory = loaded.theory
  and contexts = List.map snd loaded.dependencies in
  let config = configuration ~roots backend in
  let mappings, target = chosen (Mapping_configuration.assemble ~backend theory (List.hd config.targets)) in
  let operations, target = chosen (Quotient_configuration.assemble ~contexts theory ~mappings target) in
  let requested = List.map (fun root -> "IntegerRuntimeProbe." ^ root) roots in
  let control = Search_control.start {Search_control.default with max_steps = config.max_steps} in
  let plan = Plan.build ~control ~mappings ~operations ~registry:Backend.defaults
      ~profile:(if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id)
      ~contexts theory requested in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

let rust_client = {|
fn main() {
    use graded_rational::Integer;
    assert_eq!(compute_zero(), Integer::from(0));
    assert_eq!(compute_one(), Integer::from(1));
    assert_eq!(compute_negate(Integer::from(7)), Integer::from(-7));
    assert_eq!(compute_add(Integer::from(-7), Integer::from(12)), Integer::from(5));
    assert_eq!(compute_multiply(Integer::from(-7), Integer::from(12)), Integer::from(-84));
    assert_eq!(compute_embed(graded_rational::natural_of_small(13)), Integer::from(13));
    assert!(compute_at_most(Integer::from(-9), Integer::from(9)));
    assert!(compute_equal(Integer::from(-9), Integer::from(-9)));
    assert!(!compute_equal(Integer::from(-9), Integer::from(9)));
    assert_eq!(compute_magnitude(Integer::from(-13)).to_string(), "13");
    for a in [-13, -1, 0, 1, 13] {
        for b in [-5, -1, 0, 1, 5] {
            let x = Integer::from(a); let y = Integer::from(b);
            let eq = compute_euclidean_quotient(x.clone(), y.clone());
            let er = compute_euclidean_remainder(x.clone(), y.clone());
            let fq = compute_floored_quotient(x.clone(), y.clone());
            let fr = compute_floored_remainder(x.clone(), y.clone());
            assert_eq!(x, y.clone() * eq + er);
            assert_eq!(x, y.clone() * fq + fr);
            if b == 0 {
                assert_eq!(compute_euclidean_quotient(x.clone(), y.clone()), Integer::from(0));
                assert_eq!(compute_euclidean_remainder(x.clone(), y.clone()), x);
                assert_eq!(compute_floored_quotient(x.clone(), y.clone()), Integer::from(0));
                assert_eq!(compute_floored_remainder(x.clone(), y.clone()), x);
            }
        }
    }
}
|}

let ocaml_client = {|
let () =
  assert (Z.equal Graded.compute_zero Z.zero);
  assert (Z.equal Graded.compute_one Z.one);
  assert (Z.equal (Graded.compute_negate (Z.of_int 7)) (Z.of_int (-7)));
  assert (Z.equal (Graded.compute_add (Z.of_int (-7)) (Z.of_int 12)) (Z.of_int 5));
  assert (Z.equal (Graded.compute_multiply (Z.of_int (-7)) (Z.of_int 12)) (Z.of_int (-84)));
  assert (Z.equal (Graded.compute_embed (Graded_rational.natural_of_small 13)) (Z.of_int 13));
  assert (Graded.compute_at_most (Z.of_int (-9)) (Z.of_int 9));
  assert (Graded.compute_equal (Z.of_int (-9)) (Z.of_int (-9)));
  assert (not (Graded.compute_equal (Z.of_int (-9)) (Z.of_int 9)));
  assert (Z.equal (Graded_rational.integer_of_natural (Graded.compute_magnitude (Z.of_int (-13)))) (Z.of_int 13));
  List.iter (fun a -> List.iter (fun b ->
      let x = Z.of_int a and y = Z.of_int b in
      let eq = Graded.compute_euclidean_quotient x y
      and er = Graded.compute_euclidean_remainder x y
      and fq = Graded.compute_floored_quotient x y
      and fr = Graded.compute_floored_remainder x y in
      assert (Z.equal x (Z.add (Z.mul y eq) er));
      assert (Z.equal x (Z.add (Z.mul y fq) fr));
      if b = 0 then begin
        assert (Z.equal eq Z.zero && Z.equal er x);
        assert (Z.equal fq Z.zero && Z.equal fr x)
      end) [-5; -1; 0; 1; 5]) [-13; -1; 0; 1; 13]
|}

let () =
  run "checked integer mappings generate exact native operations" (fun () ->
      let loaded = Library_fixture.load_text (Foundation.create (Bootstrap.create ()))
          "IntegerRuntimeProbe" fixture in
      List.iter (fun backend ->
          let candidate = generate loaded backend in
          let source = String.concat "\n" (List.filter_map (fun (artifact : Native.artifact) ->
              if artifact.role = Native.Source then Some artifact.contents else None) candidate.artifacts) in
          List.iter (fun operation -> check ("generated call to " ^ operation) (contains source operation))
            ["zero_integer"; "one_integer"; "negate_integer"; "add_integer";
             "multiply_integer"; (if backend = "rust" then "natural_to_integer" else "integer_of_natural");
             "less_equal_integer"; "equal_integer";
             "magnitude_integer"; "euclidean_quotient_integer"; "euclidean_remainder_integer";
             "floored_quotient_integer"; "floored_remainder_integer"];
          check "representative proof helpers are not serialized"
            (not (contains source "integer_representative_euclidean_quotient") &&
             not (contains source "integer_representative_floored_quotient"));
          if backend = "rust" then Native_client.exact_rust ~client:rust_client candidate
          else Native_client.exact_ocaml ~client:ocaml_client candidate)
        ["rust"; "ocaml"]);
  run "a helper returning a callable computes it once in OCaml" (fun () ->
      let loaded = Library_fixture.load_text (Foundation.create (Bootstrap.create ()))
          "IntegerRuntimeProbe" fixture in
      let candidate = generate ~roots:(roots @ ["compute_tower"]) loaded "ocaml" in
      Native_client.exact_ocaml candidate ~client:{|
let () =
  assert (Z.equal (Graded.compute_tower (Graded_rational.natural_of_small 64) (Z.of_int 5)) (Z.of_int (-5)))
|});
  finish ()
