(** Hybrid naturals in generated OCaml: an export whose natural model is
    hybrid computes inline on the naturals that fit in an [int] and calls the
    model's own operations otherwise.

    Every natural operation of a small source theory is exported with the
    hybrid model and run natively on every pair of boundary values: zero,
    small values, the multiplication bound and its neighbours, the extreme
    [int]s and the first naturals beyond them, and naturals far beyond. Each
    result is compared with Zarith's. The export asks the model's
    [is_small], [to_small] and [small_literal] roles whether a natural is
    unboxed and for the [int] it is, and contains no [Obj]. The
    profile refuses an unknown representation, and the Rust backend refuses
    the hybrid one. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts, inputs =
  let loader, entry = Library_fixture.load_with (Foundation.create (Bootstrap.create ())) "HybridNatural" {|theory HybridNatural where
open import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
import Arithmetic.Natural.Decision
open import Arithmetic.Natural.Division
open import Arithmetic.Natural.Subtraction
open import Data.Boolean.Basic
import Data.Nat.Equality
open import Foundations.DecidableEquality
import Language.Extraction.Mappings.Array
import Language.Extraction.Mappings.Boolean
import Language.Extraction.Mappings.List
import Language.Extraction.Mappings.Maybe
import Language.Extraction.Mappings.Natural
import Language.Extraction.Mappings.Product
import Language.Extraction.Recursion
open import Order.Linear

/// Every natural operation of a hybrid model on two naturals.
def probe : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × bool × bool × ℕ × ℕ where
  probe a b =
    (a + b, a - b, a ⋅ b, a div b, a mod b, a == b, a ≤? b, Suc a,
     (case a of Zero ⇒ 7 | Suc n ⇒ n))
|} in
  entry.theory,
  List.map (fun (_, (entry : Theory_loader.entry)) -> entry.theory) (Theory_loader.entries loader),
  Source_inventory.of_loader loader

let profile ?(target = "test") ?(backend_profile = "ocaml-5.5-v1") ?(representation = "hybrid") ?(is_small = true) () =
  Printf.sprintf {|version = 1
theories = ["HybridNatural"]
roots = ["HybridNatural.probe"]
mappings = ["Language.Extraction.Mappings.Boolean.boolean", "Language.Extraction.Mappings.Product.tuple", "Language.Extraction.Mappings.Maybe.option", "Language.Extraction.Mappings.Natural.natural", "Language.Extraction.Mappings.List.list", "Language.Extraction.Mappings.Array.array"]
[targets.%s]
profile = %S
[targets.%s.natural]
type = ["Graded_rational", "natural"]
literal = ["Graded_rational", "natural_literal"]
small_literal = ["Graded_rational", "natural_of_small"]
successor = ["Graded_rational", "successor_natural"]
predecessor = ["Graded_rational", "predecessor_natural"]
add = ["Graded_rational", "add_natural"]
subtract = ["Graded_rational", "subtract_natural"]
multiply = ["Graded_rational", "multiply_natural"]
equal = ["Graded_rational", "equal_natural"]
compare = ["Graded_rational", "less_equal_natural"]
divrem = ["Graded_rational", "divide_remainder_natural"]
%sto_small = ["Graded_rational", "natural_to_small"]
representation = %S
contract = "Exact unbounded naturals, each that fits an int held unboxed as that int"
[targets.%s.symbols."HybridNatural.probe"]
name = "probe"
modules = []
|} target backend_profile target
    (if is_small then "is_small = [\"Graded_rational\", \"natural_is_small\"]\n" else "") representation target

let parse text = Profile.parse (Source.make ~uri:"memory:///hybrid-natural.toml" ~version:0 text)

let generate ~backend text =
  let config = chosen (parse text) in
  let mappings, target = chosen (Mapping_configuration.assemble ~backend theory (List.hd config.targets)) in
  let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
  let plan = Plan.build ~inputs ~mappings ~registry:Backend.defaults ~profile ~contexts theory ["HybridNatural.probe"] in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  Generation.build ~registry:Backend.defaults ~target theory plan

let contains text part =
  let rec find index = index + String.length part <= String.length text
    && (String.sub text index (String.length part) = part || find (index + 1)) in
  find 0

let () =
  run "a profile refuses an unknown natural representation" (fun () ->
      check "the representation is refused" (Result.is_error (parse (profile ~representation:"boxed" ()))));
  run "a hybrid model must say how to tell and read an unboxed natural" (fun () ->
      let config = chosen (parse (profile ~is_small:false ())) in
      match Mapping_configuration.assemble ~backend:"ocaml" theory (List.hd config.targets) with
      | Ok _ -> check "the missing is_small role is refused" false
      | Error problems -> check "the refusal names the roles" (List.exists (fun problem ->
          contains (Problem.text problem) "is_small, to_small and small_literal") problems));
  run "the Rust backend refuses the hybrid representation" (fun () ->
      let generated = generate ~backend:"rust" (profile ~backend_profile:"rust-2024-v1" ()) in
      check "no Rust candidate is generated" (not (Generation.successful generated));
      check "the refusal names the representation" (List.exists (fun problem ->
          contains (Problem.text problem) "hybrid natural representation") generated.problems));
  run "hybrid naturals agree with Zarith at every pair of boundary values" (fun () ->
      let generated = generate ~backend:"ocaml" (profile ()) in
      if not (Generation.successful generated) then
        failwith (String.concat "\n" (List.map Problem.text generated.problems));
      let candidate = Option.get generated.candidate in
      let source = List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts in
      check "the export declares the inline support module" (contains source.contents "module Hybrid_natural");
      check "the manifest records the representation assumption"
        (List.mem Ocaml_natural.assumption candidate.assumptions);
      check "the export never reinterprets a value of the natural type" (not (contains source.contents "Obj."));
      Native_client.exact_ocaml ~client:{|
let values = List.map Z.of_string ["0"; "1"; "2"; "3"; "7"; "2147483646"; "2147483647"; "2147483648";
    "2147483649"; "4294967296"; "3037000499"; "4611686018427387902"; "4611686018427387903";
    "4611686018427387904"; "9223372036854775807"; "9223372036854775808"; "18446744073709551616";
    "340282366920938463463374607431768211456"]
let natural value = Option.get (Graded_rational.natural_of_integer value)
let integer = Graded_rational.integer_of_natural
let () =
  List.iter (fun a -> List.iter (fun b ->
      let sum, (difference, (product, (quotient, (remainder, (same, (at_most, (next, previous))))))) =
        Graded.probe (natural a) (natural b) in
      let agree name actual expected =
        if not (Z.equal (integer actual) expected) then
          failwith (Printf.sprintf "%s %s %s: %s, expected %s" name (Z.to_string a) (Z.to_string b)
                      (Z.to_string (integer actual)) (Z.to_string expected)) in
      agree "add" sum (Z.add a b);
      agree "subtract" difference (if Z.leq a b then Z.zero else Z.sub a b);
      agree "multiply" product (Z.mul a b);
      agree "quotient" quotient (if Z.equal b Z.zero then Z.zero else Z.div a b);
      agree "remainder" remainder (if Z.equal b Z.zero then a else Z.rem a b);
      agree "successor" next (Z.succ a);
      agree "predecessor" previous (if Z.equal a Z.zero then Z.of_int 7 else Z.pred a);
      if same <> Z.equal a b || at_most <> Z.leq a b then failwith "comparison") values) values;
  print_string "agreed"
|} ~observe:(fun output -> check "the client ran" (output = "agreed")) candidate)

let () = finish ()
