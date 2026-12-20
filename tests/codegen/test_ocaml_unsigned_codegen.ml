(** Checked unsigned views admit scalar parameters, results and helper calls. *)
open Graded
open Graded_codegen
open Check
module R = Native_mapping_registry
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let contains text part =
  let rec find index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || find (index + 1)) in find 0
let occurrences text part =
  let rec count index total =
    if index + String.length part > String.length text then total
    else if String.sub text index (String.length part) = part then count (index + String.length part) (total + 1)
    else count (index + 1) total in count 0 0
let loaded = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "UnsignedClient" ({|theory UnsignedClient where
import Arithmetic.Natural.Addition
import Arithmetic.Natural.Basic
import Arithmetic.Natural.Division
open import Data.Word.Type
open import Language.Extraction.BitVector
open import Language.Extraction.Mappings.Word
open import Sets.Finite.Dimension
|} ^ Word_views.containers_32_64 [5; 19; 32; 64] ^ {|/// The helper remains an actual generated declaration.
def hidden5 : word 5 → word 5 where hidden5 value = value
/// A name grants no arithmetic implementation authority.
def add5 : word 5 → word 5 where add5 value = hidden5 value
/// A point-free alias retains its source documentation.
def alias5 : word 5 → word 5 where alias5 = add5
/// A source name in the target word renderer's private prefix is captured safely.
def reserved5 : word 5 → word 5 where reserved5 __graded_word_input = __graded_word_input
/// A larger logical subword uses the same physical container.
def identity19 : word 19 → word 19 where identity19 value = value
/// Full-width input needs no mask.
def identity32 : word 32 → word 32 where identity32 value = value
/// The 64-bit physical container preserves its sign bit.
def identity64 : word 64 → word 64 where identity64 value = value
/// Project the first scalar through an actual earlier unary identity.
def first5 : word 5 → word 5 → word 5 where first5 left right = hidden5 left
/// Project the final scalar by its actual source binding.
def last5 : word 5 → word 5 → word 5 where last5 left right = right
/// The selected binding can occur between two unused scalar inputs.
def middle5 : word 5 → word 5 → word 5 → word 5 where middle5 left center right = hidden5 center
/// A full-width projection preserves every bit without masking.
def last32 : word 32 → word 32 → word 32 where last32 left right = right
/// Distinct source views keep their own storage.
def mixed : word 5 → word 19 → word 5 where mixed value ignored = value
/// Multi-argument helpers are called, never eliminated as identities.
def call_projection : word 5 → word 5 where call_projection value = first5 value value
/// Unrelated source polymorphism does not consume a selected unsigned view.
def generic_identity : α → α where generic_identity value = value
/// A callable boundary needs a separate normalization model.
def callback : (word 5 → word 5) → word 5 → word 5 where callback operation value = operation value
/// A field boundary is deliberately outside scalar admission.
data holder = Hold (word 5)
def hold : word 5 → holder where hold value = Hold value
|})
let theory = loaded.theory
let contexts = theory :: List.map snd loaded.dependencies
let packages = List.filter_map Native_unsigned_package.project (Target_mapping_registry.entries (Theory.environment theory).target_mappings)
let selection = Source.whole (Source.make ~uri:"memory:///selected-unsigned-views.toml" ~version:0 "selected source views")
let mappings widths = chosen (Mapping.make_entries (List.map (fun width ->
    let entry = List.find (fun (entry:R.entry) -> entry.width=width) packages in
    let target = R.target entry ~backend:"ocaml" in
    Mapping_unsigned.pack ~selection entry target) widths))
let target extra = chosen (Profile.parse (Source.make ~uri:"memory:///unsigned-client.toml" ~version:0 ({|version = 1
theories = ["UnsignedClient"]
roots = ["UnsignedClient.alias5"]
[targets.native]
profile = "ocaml-5.5-v1"
|} ^ extra))) |> fun configuration -> List.hd configuration.targets
let generate ?(extra="") widths names =
  let mappings = mappings widths and target = target extra in
  let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile:target.profile ~contexts theory
      (List.map (fun name -> "UnsignedClient." ^ name) names) in
  Generation.build ~registry:Backend.defaults ~target theory plan
let artifact role candidate = List.find (fun (artifact:Native.artifact) -> artifact.role=role) candidate.Native.artifacts
let candidate generated =
  if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.Generation.problems));
  Option.get generated.candidate
let native ?client candidate =
  let directory = Filename.temp_file "graded-ocaml-unsigned-" "" in
  Sys.remove directory; Unix.mkdir directory 0o700;
  let write name text = Out_channel.with_open_bin (Filename.concat directory name) (fun out -> output_string out text) in
  let execute program arguments =
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.)
        ~description:"native checked unsigned identity client" ~program ~arguments () in
    if result.status <> Unix.WEXITED 0 then failwith (program ^ ": " ^ result.output) in
  Fun.protect ~finally:(fun () -> Array.iter (fun name -> Sys.remove (Filename.concat directory name))
      (Sys.readdir directory); Unix.rmdir directory) (fun () ->
    List.iter (fun (artifact:Native.artifact) -> write artifact.path artifact.contents) candidate.Native.artifacts;
    let source = artifact Source candidate and interface = artifact Interface candidate in
    let unit_name = Filename.remove_extension (Filename.basename source.path) in
    let compiler = Native_compiler.ocaml () in
    let cmi = Filename.concat directory (unit_name ^ ".cmi") and cmo = Filename.concat directory (unit_name ^ ".cmo") in
    execute compiler ["-c"; "-o"; cmi; Filename.concat directory interface.path];
    execute compiler ["-I"; directory; "-c"; "-o"; cmo; Filename.concat directory source.path];
    write "client.ml" ("open " ^ String.capitalize_ascii unit_name ^ "\n" ^ Option.value ~default:{|let () =
  List.iter (fun input ->
  let expected = Int32.logand input 31l in
  assert (add5 input = expected); assert (alias5 input = expected); assert (reserved5 input = expected))
  [0l; 31l; 32l; Int32.min_int; Int32.minus_one];
  List.iter (fun input ->
  assert (identity19 input = Int32.logand input 524287l);
  assert (identity32 input = input)) [0l; 524287l; 524288l; Int32.min_int; Int32.minus_one];
  List.iter (fun input -> assert (identity64 input = input))
  [0L; 1L; Int64.min_int; Int64.max_int; Int64.minus_one]
|} client);
    let executable = Filename.concat directory "client" in
    execute compiler ["-I"; directory; cmo; Filename.concat directory "client.ml"; "-o"; executable];
    execute executable [])
let () =
  run "checked scalar views preserve native types, docs and entry normalization" (fun () ->
      let generated = generate ~extra:{|[targets.native.symbols."UnsignedClient.hidden5"]
visibility = "private"
|} [5;19;32;64] ["add5";"alias5";"reserved5";"identity19";"identity32";"identity64"] in
      let output = candidate generated in
      let source = (artifact Source output).contents and interface = (artifact Interface output).contents in
      check "physical types are the predefined integer types" (contains interface "int32" && contains interface "int64");
      check "each subword entry masks once, while full-width entries do not mask"
        (occurrences source "Int32.logand"=5 && not (contains source "Int64.logand"));
      check "private helper is emitted without widening its interface"
        (contains source "let hidden5" && not (contains interface "val hidden5"));
      check "actual helper declarations retain source documentation"
        (contains source "name grants no arithmetic" && contains interface "point-free alias");
      let docs = (artifact Documentation output).contents in
      check "source representation documentation is transported without a fabricated datatype"
        (contains docs "5-bit fixture view" && contains docs "32-bit fixture view" && not (contains source "type word"));
      check "native unsigned storage remains an explicit external assumption"
        (List.exists (fun assumption -> contains assumption "unsigned source views") output.assumptions
         && not (List.exists (fun assumption -> contains assumption "handwritten source") output.assumptions));
      check "each emitted helper retains a serialized state" (List.for_all (fun name ->
          List.exists (fun (event:Functional_native.event) -> event.state=Serialized &&
            fst (Syntax.destruct_constant event.constant)="UnsignedClient." ^ name) generated.native_states)
          ["hidden5";"add5";"alias5";"reserved5";"identity19";"identity32";"identity64"]);
      native output);
  run "unused and nonscalar views fail at native consumption" (fun () ->
      let unused = generate [5] ["generic_identity"] in
      check "the unused view names its package and actual selection site"
        (List.exists (fun problem -> problem.Problem.code=Problem.MappingUnsignedScope
          && contains problem.message "word_5" && Option.fold ~none:false
            ~some:(fun primary -> Source.compare_range primary selection=0) problem.primary) unused.problems);
      List.iter (fun names ->
          let generated = generate [5] names in
          check "known provider is not silently ignored or widened"
            (Option.is_none generated.candidate && List.exists (fun problem ->
                 (problem.Problem.code=Problem.MappingUnsignedScope || problem.code=Problem.MappingPosition) && Option.is_some problem.primary) generated.problems))
        [["generic_identity"];["callback"];["hold"]]);
  run "unsigned primitive paths cannot be captured by generated module placement" (fun () ->
      let generated = generate ~extra:{|[targets.native.symbols."UnsignedClient.alias5"]
modules = ["Stdlib"]
|} [5] ["alias5"] in
      check "shadowing is a located refusal before serialization"
        (Option.is_none generated.candidate && List.exists (fun problem ->
            problem.Problem.code=Problem.Layout && Option.is_some problem.primary) generated.problems));
  run "identity elimination preserves explicit source layout and helper privacy checks" (fun () ->
      let shape = generate ~extra:{|[targets.native.datatypes."Data.Word.Type.word 5"]
form = "variant"
|} [5] ["alias5"] in
      check "an opaque source view cannot silently drop an explicit datatype layout"
        (Option.is_none shape.candidate && List.exists (fun problem ->
             problem.Problem.code=Problem.FunctionalLayout && Option.is_some problem.primary) shape.problems);
      let private_helper = generate ~extra:{|[targets.native.symbols."UnsignedClient.hidden5"]
file = "hidden.ml"
visibility = "private"
|} [5] ["alias5"] in
      check "an eliminated helper call does not bypass its original private cross-file access"
        (Option.is_none private_helper.candidate && List.exists (fun problem ->
             problem.Problem.code=Problem.FunctionalVisibility) private_helper.problems));
  run "same-view projections preserve scalar arity without unused masks" (fun () ->
      let generated = generate [5;32] ["first5";"last5";"middle5";"last32"] in
      let output = candidate generated in
      let source = (artifact Source output).contents in
      check "only selected subword inputs and the unary helper are normalized"
        (occurrences source "Int32.logand"=4 && not (contains source "Int64.logand"));
      check "all scalar formals remain in the native function definitions"
        (contains source "let first5 left _right" && contains source "let middle5 _left center _right");
      native ~client:{|let () =
  List.iter (fun left -> List.iter (fun right ->
    assert (first5 left right = Int32.logand left 31l);
    assert (last5 left right = Int32.logand right 31l);
    assert (middle5 left right left = Int32.logand right 31l);
    assert (last32 left right = right)) [0l; 31l; 32l; Int32.min_int; Int32.minus_one])
    [0l; 31l; 32l; Int32.min_int; Int32.minus_one];
  (* Native caller arity probe, not an effect model for source functions. *)
  let supplied = ref 0 in
  let supply value = incr supplied; value in
  assert (first5 (supply 63l) (supply 65l) = 31l);
  assert (!supplied = 2)
|} output);
  run "mixed views and multi-argument helper calls are ordinary scalar calls" (fun () ->
      let mixed = (artifact Source (candidate (generate [5;19] ["mixed"]))).contents in
      check "each view keeps its own storage, normalizing only used inputs"
        (contains mixed "let mixed value _ignored" && occurrences mixed "Int32.logand"=1);
      let call = (artifact Source (candidate (generate [5] ["call_projection"]))).contents in
      check "a multi-argument helper call keeps every supplied argument" (contains call "first5 value value"));
  run "a checked user datatype view is opaque by nominal identity" (fun () ->
      let loaded = Unsigned_fixture.load (Foundation.create (Bootstrap.create ())) in
      let theory = loaded.theory in
      let entry = Option.get (Option.bind
          (Target_mapping_registry.find (Theory.environment theory).target_mappings (Ident.of_string "UserUnsigned.channel_storage"))
          Native_unsigned_package.project) in
      let requested = R.target entry ~backend:"ocaml" in
      let mappings = chosen (Mapping.make_entries [Mapping_unsigned.pack entry requested]) in
      let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.ocaml.id
          ~contexts:(theory :: List.map snd loaded.dependencies) theory ["UserUnsigned.echo";"UserUnsigned.echoed"] in
      let configuration = target "" in
      let generated = Generation.build ~registry:Backend.defaults ~target:configuration theory plan in
      let output = candidate generated in
      check "the exact user view hides the datatype and its backing field"
        (Option.fold ~none:false ~some:(fun source -> source.Functional_program.datatypes=[] && source.constructors=[]) generated.functional);
      check "the public API contains primitive scalars and both source docs"
        (contains (artifact Interface output).contents "int32" &&
         contains (artifact Documentation output).contents "nominal user carrier" &&
         contains (artifact Documentation output).contents "Channel identifiers use explicit");
      check "no source constructor or field representation is fabricated"
        (not (contains (artifact Source output).contents "Store") && occurrences (artifact Source output).contents "Int32.logand"=2);
      check "transported source evidence remains closed and constructive"
        (Kernel.hypotheses entry.certificate.theorem=[] && Kernel.context entry.certificate.theorem=[] &&
         (Kernel.grade entry.certificate.theorem)=World.intuitionistic);
      native ~client:{|let () =
  List.iter (fun input ->
    let expected = Int32.logand input 31l in
    assert (echo input = expected); assert (echoed input = expected))
    [0l; 1l; 31l; 32l; Int32.min_int; Int32.minus_one]
|} output);
  finish ()
