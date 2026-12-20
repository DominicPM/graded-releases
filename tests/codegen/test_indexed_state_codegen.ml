(** A solver-shaped state: a record of arrays updated in a fuel loop,
    exported at concrete types with native naturals, arrays and options, and
    compared natively with a direct implementation. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "IndexedState" {|theory IndexedState where
open import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
open import Data.Array.Basic as Array
open import Data.Maybe.Basic
import Language.Extraction.Mappings.Array
import Language.Extraction.Mappings.Boolean
import Language.Extraction.Mappings.List
import Language.Extraction.Mappings.Maybe
import Language.Extraction.Mappings.Natural
import Language.Extraction.Mappings.Product
import Language.Extraction.Recursion

/// A search state: a value store and a counter store indexed by variable,
/// and the number of steps taken.
structure state = values : array ℕ, counts : array ℕ, steps : ℕ

/// The entry at an index, or zero beyond the end.
def read : array ℕ → ℕ → ℕ where read a i = default 0 (get a i)

/// One step at an index: add the value there to its counter, then record
/// the index as the value.
def step : ℕ → state → state where
  step i s =
    mk_state (set (values s) i i)
      (set (counts s) i (read (counts s) i + read (values s) i))
      (Suc (steps s))

/// Take one step at each index below the fuel, from the highest down.
fun run : ℕ → state → state where
  run Zero s = s |
  run (Suc fuel) s = run fuel (step fuel s)

/// The initial state over a number of variables, every value one.
def initial : ℕ → state where initial n = mk_state (make n 1) (make n 0) 0

/// The sum of the entries of an array.
def total : array ℕ → ℕ where total a = fold (λx y. x + y) 0 a

/// Run one pass over a fresh state and sum its counters.
def workload : ℕ → ℕ where workload n = total (counts (run n (initial n)))
|}

let roots = ["IndexedState.read"; "IndexedState.step"; "IndexedState.run";
             "IndexedState.initial"; "IndexedState.workload"]

let generate backend =
  let profile, module_name, type_name = if backend = "rust" then Compatibility.rust.id, "graded_rational", "Natural"
    else Compatibility.ocaml.id, "Graded_rational", "natural" in
  let text = Printf.sprintf {|version = 1
theories = ["IndexedState"]
roots = [%s]
mappings = ["Language.Extraction.Mappings.Boolean.boolean", "Language.Extraction.Mappings.Product.tuple", "Language.Extraction.Mappings.Maybe.option", "Language.Extraction.Mappings.Natural.natural", "Language.Extraction.Mappings.List.list"%s]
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
equal = [%S, "equal_natural"]
index = [%S, "natural_index"]
of_index = [%S, "natural_of_index"]
contract = "Exact unbounded naturals under the documented runtime contract"
|} (String.concat ", " (List.map (Printf.sprintf "%S") roots))
      (if backend = "rust" then {|, "Language.Extraction.Mappings.Array.array"|} else "") profile module_name type_name
      module_name module_name module_name module_name module_name module_name module_name module_name module_name in
  let config = chosen (Profile.parse (Source.make ~uri:"memory:///indexed-state.toml" ~version:0 text)) in
  let mappings, target = chosen (Mapping_configuration.assemble ~backend theory (List.hd config.targets)) in
  let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

let source (candidate : Native.candidate) =
  (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents

let () =
  run "an indexed state record exports to OCaml" (fun () ->
      let candidate = generate "ocaml" in
      check "the state is a native record" (contains (source candidate) "type state = {");
      Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let () =
  let final = run (n 3) (initial (n 3)) in
  assert (Stdlib.List.for_all2 Graded_rational.equal_natural final.values.to_list [n 0; n 1; n 2]);
  assert (Stdlib.List.for_all2 Graded_rational.equal_natural final.counts.to_list [n 1; n 1; n 1]);
  assert (Graded_rational.equal_natural final.steps (n 3));
  assert (Graded_rational.equal_natural (read (initial (n 1)).values (n 1)) (n 0));
  assert (Graded_rational.equal_natural (workload (n 1000)) (n 1000))
|} candidate);
  run "an indexed state record exports to Rust" (fun () ->
      let candidate = generate "rust" in
      check "the state is a native record" (contains (source candidate) "pub struct State {");
      check "the stores are vectors" (contains (source candidate) "pub values: Vec<Natural>");
      check "a step takes its state apart instead of copying it" (contains (source candidate) "let State {"
          && not (contains (source candidate) "s.clone()"));
      check "a store is read before another field moves it" (not (contains (source candidate) "values_1.clone()"));
      check "no array or state is copied" (List.for_all (fun (clone : Native.clone) -> not clone.array) candidate.clones);
      check "a read borrows its store" (contains (source candidate) "pub fn read(a: &[Natural]");
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn naturals(values: &[u64]) -> Vec<Natural> {
    values.iter().copied().map(n).collect()
}
// The same pass written directly over machine integers.
fn reference(size: usize) -> (Vec<u64>, Vec<u64>) {
    let mut values = vec![1; size];
    let mut counts = vec![0; size];
    for index in (0..size).rev() {
        counts[index] += values[index];
        values[index] = index as u64;
    }
    (values, counts)
}
fn main() {
    let final_state = run(n(3), initial(n(3)));
    assert_eq!(final_state.values, naturals(&[0, 1, 2]));
    assert_eq!(final_state.counts, naturals(&[1, 1, 1]));
    assert_eq!(final_state.steps, n(3));
    assert_eq!(read(&naturals(&[4]), n(1)), n(0));
    for size in [0, 1, 2, 7, 64, 1000] {
        let generated = run(n(size), initial(n(size)));
        let (values, counts) = reference(size as usize);
        assert_eq!(generated.values, naturals(&values));
        assert_eq!(generated.counts, naturals(&counts));
        assert_eq!(generated.steps, n(size));
    }
    // Fuel beyond the stores leaves them unchanged at the missing indices.
    let beyond = run(n(5), initial(n(2)));
    assert_eq!(beyond.values, naturals(&[0, 1]));
    assert_eq!(beyond.counts, naturals(&[1, 1]));
    assert_eq!(workload(n(1000)), n(1000));
}
|} candidate);
  finish ()
