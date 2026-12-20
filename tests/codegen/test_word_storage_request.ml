(** Actual checked source views supply requests, without admitting operations. *)
open Graded
open Graded_codegen
open Kernel
open Syntax
open Check
module R = Native_mapping_registry
let source = {|theory StorageRequests where
import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
import Arithmetic.Natural.Division
open import Data.Word.Type
open import Language.Extraction.BitVector
open import Language.Extraction.Mappings.Word
open import Sets.Finite.Dimension

lemma actual:
  shows natural_representation Prelude.Addition.plus_nat.add powers_of_two (mod)
    (Suc (Suc (Suc (Suc Zero)))) (unsigned : word 4 → ℕ) (from_natural : ℕ → word 4)
proof -
  have unsigned_representation (Suc (Suc (Suc (Suc Zero))))
      (unsigned : word 4 → ℕ) (from_natural : ℕ → word 4)
    using word_representation[where α = 4] by simp
  then show ?thesis by (rule unsigned_natural_representation)
qed
|}
let theory =
  let foundation = Foundation.create (Bootstrap.create ()) in
  (Library_fixture.load_text foundation "StorageRequests" source).theory
let evidence name = let fact = Theory.fact theory (Ident.of_string name) in
  {Native_natural_model.fact = fact.name; theorem = List.hd fact.theorems; origin = None}
let location = Source.whole (Source.make ~uri:"memory:///request.toml" ~version:7 "native storage request")
let target backend storage_bits = {R.backend; storage_bits; narrowing = R.Mask; origin = Some location}
let request backend containers = {R.backend; containers; origin = Some location}
let package =
  let certificate = evidence "StorageRequests.actual" in
  let width, encode, decode = match snd (strip_applications (conclusion certificate.theorem)) with
    | [_;_;_;width;encode;decode] -> width, encode, decode | _ -> assert false in
  let source_type, _ = destruct_function_type (type_of encode) in
  R.make (Theory.signature theory) ~name:(Ident.of_string "Arbitrary.storage") ~source_type ~width:4 ~encode ~decode
    ~model:(Native_natural_model.make (Theory.signature theory) (evidence "Language.Extraction.BitVector.natural_arithmetic_model"))
    ~certificate ~width_equality:(reflexivity ~context:(Context.of_terms []) width) ~requests:[request "rust" [32]; request "ocaml" [32]] ~origin:None
let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
let located code = function
  | Ok _ -> false
  | Error problems -> List.exists (fun (problem : Problem.t) -> problem.code = code &&
      Option.equal (fun a b -> Source.compare_range a b = 0) problem.primary (Some location)) problems
let () =
  run "Rust capability adaptation consumes a request and preserves refusal locations" (fun () ->
      let entry, request = List.hd (R.select ~bound:World.intuitionistic (Theory.signature theory) ~backend:"rust" [package]) in
      let selected = chosen (Rust_word.storage_request entry request) in
      check "actual logical width and requested container retained"
        (Rust_word.logical_bits selected = 4 && Rust_word.storage_bits selected = 32 && Rust_word.narrowing selected = Mask);
      check "another native container is supported" (Result.is_ok (Rust_word.storage_request entry (target "rust" 64)));
      check "wrong backend refused at request" (located Problem.RustWordBackend (Rust_word.storage_request entry (target "ocaml" 32)));
      check "unsupported container refused at request" (located Problem.RustWordStorage (Rust_word.storage_request entry (target "rust" 24)));
      check "narrowing inconsistency refused at request" (located Problem.RustWordNarrowing
          (Rust_word.storage_request entry {request with narrowing = R.Exact})));
  run "OCaml capability adaptation consumes a request and preserves refusal locations" (fun () ->
      let entry, request = List.hd (R.select ~bound:World.intuitionistic (Theory.signature theory) ~backend:"ocaml" [package]) in
      let selected = chosen (Ocaml_word.storage_request entry request) in
      check "logical width and OCaml container retained"
        (Ocaml_word.logical_bits selected = 4 && Ocaml_word.storage_bits selected = 32 &&
         Ocaml_word.narrowing selected = Mask && Ocaml_word.ocaml_type selected = "int32");
      check "OCaml 64-bit container supported" (Result.is_ok (Ocaml_word.storage_request entry (target "ocaml" 64)));
      check "foreign backend refused at request" (located Problem.OcamlWordBackend (Ocaml_word.storage_request entry (target "rust" 32)));
      check "unsupported OCaml container refused at request" (located Problem.OcamlWordStorage (Ocaml_word.storage_request entry (target "ocaml" 16)));
      check "inconsistent narrowing refused at request" (located Problem.OcamlWordNarrowing
          (Ocaml_word.storage_request entry {request with narrowing = R.Exact})));
  finish ()
