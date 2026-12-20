(** Selected source addition through both existing fixed-width emitters. *)
open Graded
open Graded_codegen
open Check
open Kernel
open Syntax
module U = Unsigned_addition_reference
module N = Unsigned_addition_native
module R = Native_mapping_registry

let () =
  if not (Array.length Sys.argv = 2 && Sys.argv.(1) = "--bounded-child") then begin
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 120.)
        ~description:"source-backed unsigned native addition" ~program:Sys.executable_name
        ~arguments:["--bounded-child"] () in
    print_string result.output;
    exit (match result.status with Unix.WEXITED code -> code | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> 1)
  end
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let loaded = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "UnsignedNative" ({|theory UnsignedNative where
import Arithmetic.Natural.Addition
import Arithmetic.Natural.Basic
import Arithmetic.Natural.Division
open import Data.Word.Ring
open import Data.Word.Type
open import Language.Extraction.BitVector
open import Language.Extraction.Mappings.Word
open import Language.Extraction.NaturalEvaluation
open import Sets.Finite.Dimension
|} ^ Word_views.containers_32_64 ~evaluation:true [5; 32; 64])
let theory = loaded.theory
let contexts = List.map snd loaded.dependencies
let signature = Theory.signature theory
let packages = List.filter_map Native_unsigned_package.project
    (Target_mapping_registry.entries (Theory.environment theory).target_mappings)
let package width = List.find (fun (entry : R.entry) -> entry.width = width) packages
let receipt entry =
  let dimension = match snd (strip_applications entry.R.decode) with
    | [dimension] -> dimension | _ -> failwith "missing actual dimension" in
  let binary = make_function_type (entry.source_type, make_function_type (entry.source_type, entry.source_type)) in
  let head = make_constant_at_type signature
      ("Data.Word.Ring.plus_word.add", make_function_type (type_of dimension, binary)) in
  chosen (U.create ~contexts theory ~entry (make_application (head, dimension)))
let mappings entry backend =
  let target = R.target entry ~backend:backend in
  chosen (Mapping.make_entries [Mapping_unsigned.pack entry target])
let receipts = lazy (List.map (fun width -> let entry = package width in entry, receipt entry) [5;32;64])
let request backend receipt = R.target (U.entry receipt) ~backend:backend
let rust_input receipt name =
  let storage = chosen (Rust_word.storage_request (U.entry receipt) (request "rust" receipt)) in
  chosen (Rust_word.input storage ~name)
let ocaml_input receipt name =
  let storage = chosen (Ocaml_word.storage_request (U.entry receipt) (request "ocaml" receipt)) in
  chosen (Ocaml_word.input storage ~name)
let rust ?control ?world ?implementations mappings receipt =
  N.rust ?control ?world ?implementations ~contexts theory ~mappings
    ~left:(rust_input receipt "left") ~right:(rust_input receipt "right") receipt
let ocaml mappings receipt = N.ocaml ~contexts theory ~mappings
    ~left:(ocaml_input receipt "left") ~right:(ocaml_input receipt "right") receipt
let () =
  run "actual selected source and target requests remain inspectable" (fun () ->
      List.iter (fun (entry, receipt) ->
          let rust_map = mappings entry "rust" and ocaml_map = mappings entry "ocaml" in
          let rust = chosen (rust rust_map receipt) and ocaml = chosen (ocaml ocaml_map receipt) in
          check "same sealed receipt retained" (N.receipt rust == receipt && N.receipt ocaml == receipt);
          check "actual selected requests retained"
            ((N.target rust).backend = "rust" && (N.target ocaml).backend = "ocaml");
          check "rendering has the exact logical width"
            (Rust_word.logical_bits (Rust_word.expression_storage (N.expression rust)) = entry.width &&
             Ocaml_word.logical_bits (Ocaml_word.expression_storage (N.expression ocaml)) = entry.width))
        (Lazy.force receipts));
  run "complete mapping selection and immutable package are mandatory" (fun () ->
      let entry, receipt = List.hd (Lazy.force receipts) in
      check "missing selected view refused" (Result.is_error (rust Mapping.empty receipt));
      check "wrong backend refused" (Result.is_error (rust (mappings entry "ocaml") receipt));
      let clone = R.make signature ~name:entry.name ~source_type:entry.source_type ~width:entry.width
          ~encode:entry.encode ~decode:entry.decode ~model:entry.model ~certificate:entry.certificate
          ~width_equality:entry.width_equality ~requests:entry.requests ~origin:entry.origin in
      check "equivalent package is not the retained package" (clone != entry &&
          Result.is_error (rust (mappings clone "rust") receipt));
      let invalid = Mapping_entry.provider ~name:"unrelated-refusal"
          ~subject:(fun () -> Mapping_entry.Operation (Native_natural_model.addition entry.model))
          ~validate:(fun _ () -> Error [Problem.make Problem.PartialEmpty "unrelated mapping refused"])
          ~evidence:(fun () -> []) ~protection:(fun () -> {Mapping_entry.types=[]; terms=[]}) in
      let complete = chosen (Mapping.make_entries
          (Mapping.entries (mappings entry "rust") @ [Mapping_entry.pack invalid ()])) in
      check "unrelated invalid mapping also refused" (match rust complete receipt with
        | Error problems -> List.exists (fun (problem : Problem.t) -> problem.code = Problem.PartialEmpty) problems
        | Ok _ -> false));
  run "source world and shared controls are revalidated" (fun () ->
      let entry, receipt = List.hd (Lazy.force receipts) in
      let mappings = mappings entry "rust" in
      check "world change refused" (Result.is_error (rust ~world:World.classical mappings receipt));
      let source = U.source receipt in
      let selected = chosen (Equation_bundle.entry signature ~constant:source.constant
          ~equations:[Conversion.reflexive source.constant] ~origin:source.origin) in
      let implementations = chosen (Equation_bundle.select
          [chosen (Equation_bundle.make ~name:"changed-selected-word-addition" [selected])]) in
      check "changed original source choice refused" (Result.is_error
          (rust ~implementations mappings receipt));
      let foreign = rust_input (snd (List.nth (Lazy.force receipts) 1)) "left" in
      check "operand with another storage refused" (match N.rust ~contexts theory ~mappings
          ~left:foreign ~right:(rust_input receipt "right") receipt with
        | Error problems -> List.exists (fun (problem : Problem.t) -> problem.code = Problem.UnsignedAddition) problems
        | Ok _ -> false);
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      Search_control.step control;
      check "allowance not reset" (try ignore (rust ~control mappings receipt); false
        with Search_control.Resource_limit _ -> true));
  finish ()
