(** Selected checked word additions become native fixed-width arithmetic. *)
open Graded
open Graded_codegen
open Check
open Kernel
open Syntax
module F = Functional_operation
module U = Unsigned_addition_reference
module R = Native_mapping_registry
module Nat = Big_natural

let () =
  if not (Array.length Sys.argv = 2 && Sys.argv.(1) = "--bounded-child") then begin
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 600.)
        ~description:"native word operation generation" ~program:Sys.executable_name
        ~arguments:["--bounded-child"] () in
    print_string result.output;
    exit (match result.status with Unix.WEXITED code -> code | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> 1)
  end
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let contains text part =
  let rec find index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || find (index + 1)) in find 0
let loaded = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "WordOperations" ({|theory WordOperations where
import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
import Arithmetic.Natural.Division
open import Data.Word.Ring
open import Data.Word.Type
open import Language.Extraction.BitVector
open import Language.Extraction.Mappings.Word
open import Language.Extraction.NaturalEvaluation
open import Sets.Finite.Dimension
|} ^ Word_views.containers_32_64 ~evaluation:true [5; 32; 64] ^ {|/// Add two five-bit words.
def add5 : word 5 → word 5 → word 5 where add5 left right = left + right
/// Add two thirty-two-bit words.
def add32 : word 32 → word 32 → word 32 where add32 left right = left + right
/// Add two sixty-four-bit words.
def add64 : word 64 → word 64 → word 64 where add64 left right = left + right
/// Keep a thirty-two-bit word.
def keep32 : word 32 → word 32 where keep32 value = value
/// An addition whose operand is a generated helper call.
def with_helper : word 32 → word 32 → word 32 where with_helper left right = keep32 left + right
/// Nested additions through a generated binary helper.
def sum5 : word 5 → word 5 → word 5 → word 5 where sum5 first second third = add5 first second + third
/// One parameter supplies both operands.
def twice5 : word 5 → word 5 where twice5 value = value + value
/// A callable boundary remains outside the scalar word fragment.
def apply5 : (word 5 → word 5) → word 5 → word 5 where apply5 operation value = operation value + value
|})
let theory = loaded.theory
let contexts = List.map snd loaded.dependencies
let signature = Theory.signature theory
let packages = List.filter_map Native_unsigned_package.project
    (Target_mapping_registry.entries (Theory.environment theory).target_mappings)
let package width = List.find (fun (entry : R.entry) -> entry.width = width) packages
let receipt (entry : R.entry) =
  let dimension = match snd (strip_applications entry.decode) with
    | [dimension] -> dimension | _ -> failwith "missing actual dimension" in
  let binary = make_function_type (entry.source_type, make_function_type (entry.source_type, entry.source_type)) in
  let head = make_constant_at_type signature ("Data.Word.Ring.plus_word.add", make_function_type (type_of dimension, binary)) in
  chosen (U.create ~contexts theory ~entry (make_application (head, dimension)))
let receipts = lazy (List.map (fun width -> width, receipt (package width)) [5; 32; 64])
let mappings backend widths = chosen (Mapping.make_entries (List.map (fun width ->
    let entry = package width in
    Mapping_unsigned.pack entry (R.target entry ~backend:backend)) widths))
let target profile = chosen (Profile.parse (Source.make ~uri:"memory:///word-operations.toml" ~version:0
    (Printf.sprintf {|version = 1
theories = ["WordOperations"]
roots = ["WordOperations.add5"]
[targets.native]
profile = %S
|} profile))) |> fun configuration -> List.hd configuration.targets
let backend profile = if profile = Compatibility.rust.id then "rust" else "ocaml"
(* Each program selects exactly the views and operations it uses. *)
let generate ?(selected = true) profile widths names =
  let mappings = mappings (backend profile) widths in
  let receipts = List.filter_map (fun (width, receipt) -> if List.mem width widths then Some receipt else None)
      (Lazy.force receipts) in
  let operations = if selected then chosen (F.select ~contexts theory ~mappings receipts) else (F.empty ()) in
  let plan = Plan.build ~operations ~mappings ~registry:Backend.defaults ~profile ~contexts theory
      (List.map (fun name -> "WordOperations." ^ name) names) in
  Generation.build ~registry:Backend.defaults ~target:(target profile) theory plan
let candidate generated =
  if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.Generation.problems));
  Option.get generated.candidate
let source candidate = (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.Native.artifacts).contents
let programs = [[5; 32; 64], ["add5"; "sum5"; "twice5"; "add32"; "with_helper"; "add64"]]

(* Raw container values include bits above the logical width, which every
   entry normalizes; expected results are computed independently here. *)
let samples physical = Nat.[zero; one; of_int 15; of_int 16; of_int 31; of_int 32;
    pow (of_int 2) (physical - 1); sub (pow (of_int 2) physical) one]
let reduce width value = snd (Nat.divmod value (Nat.pow (Nat.of_int 2) width))
let cases physical width = List.concat_map (fun left -> List.map (fun right ->
    left, right, reduce width (Nat.add (reduce width left) (reduce width right))) (samples physical)) (samples physical)
let native profile candidates =
  let directory = Filename.temp_file "graded-word-operations-" "" in
  Sys.remove directory; Unix.mkdir directory 0o700;
  let write name text = Out_channel.with_open_bin (Filename.concat directory name) (fun out -> output_string out text) in
  let execute program arguments =
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 60.)
        ~description:"native word operation client" ~program ~arguments () in
    if result.status <> Unix.WEXITED 0 then failwith (program ^ ": " ^ result.output) in
  Fun.protect ~finally:(fun () -> Array.iter (fun name -> Sys.remove (Filename.concat directory name))
      (Sys.readdir directory); Unix.rmdir directory) (fun () ->
    (* Each program is its own unit: word0, word1 and word2. *)
    List.iteri (fun index candidate -> List.iter (fun (artifact : Native.artifact) ->
        let extension = Filename.extension artifact.path in
        let name = if artifact.role = Documentation then Printf.sprintf "word%d.md" index
          else Printf.sprintf "word%d%s" index extension in
        write name artifact.contents) candidate.Native.artifacts) candidates;
    let units = List.mapi (fun index _ -> Printf.sprintf "word%d" index) candidates in
    let checks = Buffer.create 65536 in
    let executable = Filename.concat directory "client" in
    let rust = backend profile = "rust" in
    let literal physical value =
      if rust then Nat.to_string value ^ "u" ^ string_of_int physical
      else Printf.sprintf "(Int%d.of_string %S)" physical ("0u" ^ Nat.to_string value) in
    let assertion name arguments expected = Buffer.add_string checks
        (if rust then Printf.sprintf "    assert_eq!(%s(%s), %s);\n" name (String.concat ", " arguments) expected
         else Printf.sprintf "  assert (%s %s = %s);\n" name (String.concat " " arguments) expected) in
    List.iter (fun (name, physical, width) -> List.iter (fun (left, right, expected) ->
        assertion name [literal physical left; literal physical right] (literal physical expected)) (cases physical width))
      ["add5", 32, 5; "add32", 32, 32; "add64", 64, 64; "with_helper", 32, 32];
    List.iter (fun value -> let reduced = reduce 5 value in
        assertion "twice5" [literal 32 value] (literal 32 (reduce 5 (Nat.add reduced reduced)));
        assertion "sum5" [literal 32 value; literal 32 value; literal 32 value]
          (literal 32 (reduce 5 (Nat.add reduced (Nat.add reduced reduced))))) (samples 32);
    if rust then begin
      write "client.rs" (String.concat "" (List.map (fun unit ->
          Printf.sprintf "mod %s { include!(%S); }\nuse %s::*;\n" unit (unit ^ ".rs") unit) units) ^
        "fn main() {\n" ^ Buffer.contents checks ^ "}\n");
      execute (Native_compiler.rust ()) ["--edition=2024"; "-C"; "overflow-checks=yes";
        Filename.concat directory "client.rs"; "-o"; executable]
    end else begin
      write "client.ml" (String.concat "" (List.map (fun unit -> "open " ^ String.capitalize_ascii unit ^ "\n") units) ^
        "let () =\n" ^ Buffer.contents checks ^ "  ()\n");
      let compiler = Native_compiler.ocaml () in
      let path name = Filename.concat directory name in
      List.iter (fun unit ->
          execute compiler ["-c"; "-o"; path (unit ^ ".cmi"); path (unit ^ ".mli")];
          execute compiler ["-I"; directory; "-c"; "-o"; path (unit ^ ".cmo"); path (unit ^ ".ml")]) units;
      execute compiler (["-I"; directory; "-o"; executable] @ List.map (fun unit -> path (unit ^ ".cmo")) units @ [path "client.ml"])
    end;
    execute executable [])
let () =
  List.iter (fun profile ->
      run ("selected word additions become native arithmetic for " ^ profile) (fun () ->
          let candidates = List.map (fun (widths, names) ->
              let generated = generate profile widths names in
              let output = candidate generated in
              check "the source implementation of word addition is not emitted as a helper"
                (not (List.exists (fun (event : Functional_native.event) ->
                    fst (destruct_constant event.constant) = "Data.Word.Ring.plus_word.add") generated.native_states));
              let report = Generation.json generated in
              check "source certification remains separate from native semantics"
                (Graded_wire.Json.member "sourceCertified" report = Graded_wire.Json.Bool true
                 && Graded_wire.Json.member "nativeModelChecked" report = Graded_wire.Json.Bool false);
              check "the native addition contract is an explicit external assumption"
                (List.exists (fun assumption -> contains assumption "modular addition") output.Native.assumptions);
              output) programs in
          let text = String.concat "\n" (List.map source candidates) in
          check "the checked operation, not its implementation, reaches native code"
            (if backend profile = "rust" then contains text "wrapping_add"
             else contains text "Int32.add" && contains text "Int64.add");
          native profile candidates);
      run ("unselected and callable word additions are refused for " ^ profile) (fun () ->
          let unselected = generate ~selected:false profile [5] ["add5"] in
          check "an unselected operation is not silently lowered"
            (Option.is_none unselected.candidate && unselected.problems <> []);
          let callable = generate profile [5] ["apply5"] in
          check "a callable word boundary has a located position refusal"
            (Option.is_none callable.candidate && List.exists (fun (problem : Problem.t) ->
                 problem.code = Problem.MappingPosition && Option.is_some problem.primary) callable.problems)))
    [Compatibility.ocaml.id; Compatibility.rust.id];
  finish ()
