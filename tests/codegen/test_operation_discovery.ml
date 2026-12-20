(** Word operations on the instances of a view family are discovered by their
    checked shape at each width a program reaches. *)
open Graded
open Graded_codegen
open Check
module F = Functional_operation
module I = Functional_ir

let () =
  if not (Array.length Sys.argv = 2 && Sys.argv.(1) = "--bounded-child") then begin
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 600.)
        ~description:"operation discovery" ~program:Sys.executable_name
        ~arguments:["--bounded-child"] () in
    print_string result.output;
    exit (match result.status with Unix.WEXITED code -> code | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> 1)
  end
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let contains text part =
  let rec find index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || find (index + 1)) in find 0
let source ~model = Printf.sprintf {|theory OperationDiscovery where
import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
open import Data.Word.Ring
open import Data.Word.Type
open import Language.Extraction.BitVector
open import Language.Extraction.Mappings.Word
%s
open import Sets.Finite.Dimension
open import Sets.Set.Basic

/// The words of every finite dimension, stored in the smallest listed container.
native_mapping word_view : dimension α ⇒ word α where
  unsigned_bitvector (dimension_of (univ : set α))
  encode (unsigned)
  decode (from_natural)
  model natural_arithmetic_model
%s  certificate word_natural_representation
  target rust unsigned 8 16 32 64
  target ocaml unsigned 63 64

/// Add three twelve-bit words.
def sum12 : word 12 → word 12 → word 12 → word 12 where sum12 first second third = first + second + third
/// Add two sixty-four-bit words.
def add64 : word 64 → word 64 → word 64 where add64 left right = left + right
/// Keep the first of two twelve-bit words.
def first12 : word 12 → word 12 → word 12 where first12 left right = left
/// A binary helper that is not an addition stays a call.
def choose12 : word 12 → word 12 → word 12 where choose12 left right = first12 left right + right
|} (if model then "open import Language.Extraction.NaturalEvaluation" else "")
  (if model then "  evaluation add_evaluates_model\n" else "")
let foundation = Foundation.create (Bootstrap.create ())
let loaded = Library_fixture.load_text foundation "OperationDiscovery" (source ~model:true)
let theory = loaded.theory
let contexts = List.map snd loaded.dependencies
let profile = chosen (Profile.parse (Source.make ~uri:"memory:///operation-discovery.toml" ~version:0 {|version = 1
theories = ["OperationDiscovery"]
roots = ["OperationDiscovery.sum12"]
[targets.native]
profile = "rust-2024-v1"
mappings = ["OperationDiscovery.word_view"]
|}))
let configured = List.hd profile.targets
let assemble theory = chosen (Mapping_configuration.assemble ~backend:"rust" theory configured)
let mappings, target = assemble theory
let plan ?(loaded = loaded) ?(mappings = mappings) names =
  Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.rust.id
    ~contexts:(List.map snd loaded.Theory_loader.dependencies) loaded.theory
    (List.map (fun name -> "OperationDiscovery." ^ name) names)
(* The twelve-bit addition as the plan sees it once instance dispatch has
   rewritten the overloaded operator. *)
let addition12 = lazy (
  let syntax = Theory.syntax theory and scope = Theory.scope theory in
  let sum = Parser.parse_term syntax ~scope "(left : word 12) + right" in
  match Source_normalisation.dispatch_conversion (Source_normalisation.create ~contexts theory) sum with
  | Ok (Some conversion) -> Syntax.right_side (Kernel.conclusion conversion)
  | _ -> failwith "the twelve-bit addition dispatches to its instance")
let views () =
  let context = Mapping_entry.context theory in
  F.with_views ~contexts theory (F.empty ()) ~resolve:(fun ty ->
      Result.bind (Mapping.instantiate context ~contexts mappings ty) (fun extended ->
          Result.map (Option.map Mapping_unsigned.entry) (Mapping_unsigned.resolve context extended ty)))
let rec nodes (expression : I.expression) = expression :: List.concat_map nodes (I.children expression)
let definition (program : Functional_program.t) name =
  let item = List.find (fun (item : Functional_program.item) ->
      match item.symbol.constant with
      | Kernel.Constant (symbol, _) -> symbol.name = "OperationDiscovery." ^ name
      | _ -> false) program.items in
  (Option.get item.definition).code
let additions (code : I.t) = List.length (List.filter (fun (expression : I.expression) ->
    match expression.node with
    | I.Operation (operation, _) -> F.kind operation = F.Unsigned_addition
    | _ -> false) (nodes code.body))
let calls name (code : I.t) = List.exists (fun (expression : I.expression) ->
    match expression.node with
    | I.Global (Kernel.Constant (symbol, _)) -> symbol.name = "OperationDiscovery." ^ name
    | _ -> false) (nodes code.body)
let width operation = (Unsigned_addition_reference.entry (Option.get (F.addition operation))).width

(* The generated module, with raw container bits above each width, against
   independently reduced sums. *)
let native (generated : Generation.t) =
  let candidate = Option.get generated.candidate in
  let directory = Filename.temp_file "graded-operation-discovery-" "" in
  Sys.remove directory; Unix.mkdir directory 0o700;
  let write name text = Out_channel.with_open_bin (Filename.concat directory name) (fun out -> output_string out text) in
  Fun.protect ~finally:(fun () -> Array.iter (fun name -> Sys.remove (Filename.concat directory name))
      (Sys.readdir directory); Unix.rmdir directory) (fun () ->
    let source = List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.Native.artifacts in
    write "discovered.rs" source.contents;
    let reduce width value = value land ((1 lsl width) - 1) in
    let samples = [0; 1; 4095; 4096; 8191; 65535] in
    let checks = List.concat_map (fun first -> List.map (fun second ->
        Printf.sprintf "    assert_eq!(sum12(%du16, %du16, 4095u16), %du16);\n" first second
          (reduce 12 (reduce 12 first + reduce 12 second + 4095))) samples) samples in
    write "client.rs" ("mod discovered { include!(\"discovered.rs\"); }\nuse discovered::*;\nfn main() {\n" ^
      String.concat "" checks ^
      "    assert_eq!(add64(u64::MAX, 2u64), 1u64);\n}\n");
    let executable = Filename.concat directory "client" in
    let execute program arguments =
      let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 60.)
          ~description:"discovered operation client" ~program ~arguments () in
      if result.status <> Unix.WEXITED 0 then failwith (program ^ ": " ^ result.output) in
    execute (Native_compiler.rust ()) ["--edition=2024"; "-C"; "overflow-checks=yes";
      Filename.concat directory "client.rs"; "-o"; executable];
    execute executable [])

let () =
  run "additions are discovered at each reached width" (fun () ->
      let built = plan ["sum12"; "add64"] in
      check "the plan is admitted" (Plan.successful built);
      let discovered = F.discovered built.operations in
      check "one receipt per head and width"
        (List.sort compare (List.map width discovered) = [12; 64]);
      let program = Functional_program.build theory (Plan.functional_selection built) in
      check "the program lowers" (Functional_program.successful program);
      check "both twelve-bit additions are operation nodes" (additions (definition program "sum12") = 2);
      check "the sixty-four-bit addition is an operation node" (additions (definition program "add64") = 1);
      check "the selection revalidates with its discovered receipts"
        (Result.is_ok (F.validate ~contexts theory ~mappings:built.mappings built.operations));
      let generated = Generation.build ~registry:Backend.defaults ~target theory built in
      check "Rust generation succeeds" (Generation.successful generated);
      let text = match generated.candidate with
        | Some candidate -> String.concat "\n" (List.map (fun (artifact : Native.artifact) -> artifact.contents) candidate.artifacts)
        | None -> "" in
      check "the additions are native wrapping additions" (contains text "wrapping_add");
      native generated);
  run "other binary heads stay ordinary calls" (fun () ->
      let built = plan ["choose12"] in
      check "the plan is admitted" (Plan.successful built);
      check "only the addition is discovered" (List.map width (F.discovered built.operations) = [12]);
      let program = Functional_program.build theory (Plan.functional_selection built) in
      let code = definition program "choose12" in
      check "the helper remains a call" (calls "first12" code);
      check "the addition is an operation node" (additions code = 1));
  run "an exhausted budget refuses discovery rather than degrading it" (fun () ->
      let selection = views () in
      let tight = Search_control.start {Search_control.default with max_steps = 50} in
      check "the budget is exhausted inside discovery"
        (try ignore (F.match_call ~control:tight selection (Lazy.force addition12)); false
         with Search_control.Resource_limit _ -> true);
      check "an interrupted attempt is not cached" (F.discovered selection = []);
      check "with its budget the same call is an addition"
        (match F.match_call selection (Lazy.force addition12) with
         | Ok (Some call) -> F.kind (F.operation call) = F.Unsigned_addition
         | _ -> false));
  run "a failure other than the candidate's refusal is an error" (fun () ->
      let unmodelled = Library_fixture.load_text foundation "OperationDiscovery" (source ~model:false) in
      let mappings, _ = assemble unmodelled.theory in
      let built = plan ~loaded:unmodelled ~mappings ["sum12"] in
      check "the export is refused, not lowered as ordinary calls" (not (Plan.successful built));
      check "the missing reference model is reported"
        (List.exists (fun (problem : Problem.t) -> problem.code = Problem.ReferenceAddition)
           (built.problems @ List.concat_map (fun (symbol : Plan.symbol) -> symbol.problems) built.symbols)));
  run "discovery is off without a view family" (fun () ->
      check "an empty selection discovers nothing" (F.discovered (F.empty ()) = []);
      let ground = chosen (Mapping.make_entries []) in
      let built = Plan.build ~mappings:ground ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts theory
          ["OperationDiscovery.first12"] in
      check "a plan without families has no discovery" (F.discovered built.operations = []));
  finish ()
