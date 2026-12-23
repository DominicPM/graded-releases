(** A linearly threaded array loop exported to OCaml, timed against the
    same loop written by hand over [Stdlib.Array] and [int].

    The source adds one to every entry of an array, pass after pass, and
    then sums the entries; each pass updates the array it is given and hands
    it on, the style of a solver's state. The export uses the natural
    operations, slot reads and work hook of the checked-in SAT solvers. The
    client checks that both versions compute the same sum and prints the
    processor time per updated entry of each and their ratio. Timings vary
    with the machine's load, so nothing here fails on them: run it with
    [dune build @tests/array-benchmark] and read the ratio. *)
open Graded
open Graded_codegen

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts, inputs =
  let loader, entry = Library_fixture.load_with (Foundation.create (Bootstrap.create ())) "ArrayBenchmark" {|theory ArrayBenchmark where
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

/// Add one to each of the entries below an index, from the last down.
fun bump : array ℕ → ℕ → array ℕ where
  bump a Zero = a |
  bump a (Suc i) = bump (set a i (default 0 (get a i) + 1)) i

/// Bump the entries below `n` a number of times.
fun passes : ℕ → array ℕ → ℕ → array ℕ where
  passes n a Zero = a |
  passes n a (Suc k) = passes n (bump a n) k

/// Add the entries below an index to a total.
fun sum_below : array ℕ → ℕ → ℕ → ℕ where
  sum_below a total Zero = total |
  sum_below a total (Suc i) = sum_below a (total + default 0 (get a i)) i

/// Bump `n` zeros `k` times and sum them.
def run : ℕ → ℕ → ℕ where
  run n k = sum_below (passes n (make n 0) k) 0 n
|} in
  entry.theory,
  List.map (fun (_, (entry : Theory_loader.entry)) -> entry.theory) (Theory_loader.entries loader),
  Source_inventory.of_loader loader

let profile = {|version = 1
theories = ["ArrayBenchmark"]
roots = ["ArrayBenchmark.run"]
mappings = ["Language.Extraction.Mappings.Boolean.boolean", "Language.Extraction.Mappings.Product.tuple", "Language.Extraction.Mappings.Maybe.option", "Language.Extraction.Mappings.Natural.natural", "Language.Extraction.Mappings.List.list", "Language.Extraction.Mappings.Array.array"]
[targets.test]
profile = "ocaml-5.5-v1"
[targets.test.options]
step = ["Solver_control", "step"]
[targets.test.natural]
type = ["Graded_rational", "natural"]
literal = ["Graded_rational", "Unlimited", "natural_literal"]
small_literal = ["Graded_rational", "Unlimited", "natural_of_small"]
successor = ["Graded_rational", "Unlimited", "successor_natural"]
predecessor = ["Graded_rational", "Unlimited", "predecessor_natural"]
add = ["Graded_rational", "Unlimited", "add_natural"]
subtract = ["Graded_rational", "Unlimited", "subtract_natural"]
multiply = ["Graded_rational", "Unlimited", "multiply_natural"]
equal = ["Graded_rational", "Unlimited", "equal_natural"]
compare = ["Graded_rational", "Unlimited", "less_equal_natural"]
divrem = ["Graded_rational", "Unlimited", "divide_remainder_natural"]
index = ["Graded_rational", "Unlimited", "natural_index"]
of_index = ["Graded_rational", "Unlimited", "natural_of_index"]
slot = ["Graded_rational", "Unlimited", "natural_slot"]
is_small = ["Graded_rational", "Unlimited", "natural_is_small"]
to_small = ["Graded_rational", "Unlimited", "natural_to_small"]
representation = "hybrid"
contract = "Exact unbounded naturals without arithmetic limits under the documented runtime contract; budget and cancellation are enforced by the work hook at loop heads, which each exact operation on an operand beyond one limb also charges for its size"
[targets.test.symbols."ArrayBenchmark.run"]
name = "run"
modules = []
|}

let () =
  let config = chosen (Profile.parse (Source.make ~uri:"memory:///array-benchmark.toml" ~version:0 profile)) in
  let mappings, target = chosen (Mapping_configuration.assemble ~backend:"ocaml" theory (List.hd config.targets)) in
  let plan = Plan.build ~inputs ~mappings ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts theory
      ["ArrayBenchmark.run"] in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Native_client.exact_ocaml ~observe:print_string ~client:{|open Graded
let size = 100_000 and rounds = 50
let steps = ref 0
let generated () =
  Solver_control.with_charge ~charge:(fun charged -> steps := !steps + charged) (fun () ->
      Option.get (Graded_rational.natural_index (run (Graded_rational.natural_of_small size) (Graded_rational.natural_of_small rounds))))
let handwritten () =
  let a = Stdlib.Array.make size 0 in
  for _ = 1 to rounds do
    for i = size - 1 downto 0 do a.(i) <- a.(i) + 1 done
  done;
  let total = ref 0 in
  for i = size - 1 downto 0 do total := !total + a.(i) done;
  !total
(* The same loop over the exact naturals' own representation. *)
let handwritten_exact () =
  let a = Stdlib.Array.make size Z.zero in
  for _ = 1 to rounds do
    for i = size - 1 downto 0 do a.(i) <- Z.succ a.(i) done
  done;
  let total = ref Z.zero in
  for i = size - 1 downto 0 do total := Z.add !total a.(i) done;
  Z.to_int !total
(* The best of a few runs, in processor time. *)
let timed f =
  let best = ref infinity and result = ref 0 in
  for _ = 1 to 3 do
    let start = Sys.time () in
    result := f ();
    best := Float.min !best (Sys.time () -. start)
  done;
  !result, !best
let () =
  let expected, hand = timed handwritten in
  let exact, hand_exact = timed handwritten_exact in
  let actual, generated = timed generated in
  if actual <> expected || exact <> expected then
    failwith (Printf.sprintf "the sums differ: generated %d, handwritten %d and %d" actual expected exact);
  let per seconds = seconds *. 1e9 /. float (size * rounds) in
  Printf.printf "array loop, %d entries, %d passes, ns per entry: generated %.1f; handwritten int %.1f (ratio %.1f), Zarith %.1f (ratio %.1f); %d work steps per run\n"
    size rounds (per generated) (per hand) (generated /. hand) (per hand_exact) (generated /. hand_exact) (!steps / 3)
|} (Option.get generated.candidate)
