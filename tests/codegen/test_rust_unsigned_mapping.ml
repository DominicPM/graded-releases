(** Source-backed unsigned scalar views through the one generic mapping path. *)
open Graded
open Graded_codegen
open Check
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let contains text part =
  let rec search index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || search (index + 1)) in search 0
let occurrences text part =
  let rec count index found =
    if index + String.length part > String.length text then found else
    if String.sub text index (String.length part) = part then count (index + String.length part) (found + 1)
    else count (index + 1) found in count 0 0
let fixture = {|theory RustUnsignedIdentity where
import Arithmetic.Natural.Addition
import Arithmetic.Natural.Basic
import Arithmetic.Natural.Division
open import Data.Word.Type
open import Language.Extraction.BitVector
open import Language.Extraction.Mappings.Word
open import Sets.Finite.Dimension
|} ^ Word_views.containers_32_64 [4; 5; 19; 32; 64] ^ {|/// Keep the four-bit source value.
def keep4 : word 4 → word 4 where keep4 value = value
/// Retain this private source helper and its original placement.
def hidden4 : word 4 → word 4 where hidden4 value = keep4 value
/// A source alias retains its checked function identity.
def alias4 : word 4 → word 4 where alias4 = keep4
/// Compose actual checked identity helpers without adding arithmetic.
def again4 : word 4 → word 4 where again4 value = hidden4 (keep4 value)
/// Keep a five-bit source value.
def keep5 : word 5 → word 5 where keep5 value = value
/// Keep a nineteen-bit source value.
def keep19 : word 19 → word 19 where keep19 value = value
/// Keep an entire 32-bit source value.
def keep32 : word 32 → word 32 where keep32 value = value
/// Keep an entire 64-bit source value.
def keep64 : word 64 → word 64 where keep64 value = value
/// A matching spelling supplies no native operation authority.
def add4 : word 4 → word 4 where add4 value = value
/// Select the first supplied scalar without evaluating a source operation.
def project4 : word 4 → word 4 → word 4 where project4 left right = left
/// Select the second scalar through an actual previously checked identity.
def right4 : word 4 → word 4 → word 4 where right4 left right = hidden4 right
/// Keep the middle scalar while retaining every public parameter.
def middle5 : word 5 → word 5 → word 5 → word 5 where middle5 first middle last = keep5 middle
/// A full-width projection needs no boundary mask.
def second32 : word 32 → word 32 → word 32 where second32 first second = keep32 second
/// Distinct represented source types keep their own storage.
def mixed4 : word 4 → word 5 → word 4 where mixed4 left right = left
/// Multi-argument helpers are called, never eliminated as identities.
def computed4 : word 4 → word 4 → word 4 where computed4 left right = project4 left (keep4 right)
/// An unrelated generic function cannot consume an unsigned representation.
def unrelated : α → α where unrelated value = value
|}
let checked = lazy (Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "RustUnsignedIdentity" fixture)
let source_entry () = Lazy.force checked
let packages () = List.filter_map Native_unsigned_package.project
    (Target_mapping_registry.entries (Theory.environment (source_entry ()).theory).target_mappings)
let roots = ["keep4"; "alias4"; "again4"; "keep5"; "keep19"; "keep32"; "keep64"; "add4";
  "project4"; "right4"; "middle5"; "second32"]
let input ?(names = roots) ?(widths = [4; 5; 19; 32; 64]) ?(override = false) () =
  let entry = source_entry () in
  let theory = entry.theory and contexts = entry.theory :: List.map snd entry.dependencies in
  let views = List.map (fun (package : Native_mapping_registry.entry) ->
      let request = Native_mapping_registry.target package ~backend:"rust" in
      Mapping_unsigned.pack package request)
      (List.filter (fun (package : Native_mapping_registry.entry) -> List.mem package.width widths) (packages ())) in
  let operations = if not override then [] else
      let operation = chosen (Mapping.external_operation (Theory.signature theory)
          ~source:(Kernel.make_constant (Theory.signature theory) ("RustUnsignedIdentity.keep4", []))
          ~target:["crate"; "external_keep"] ~kind:Function
          ~contract:{label = "explicit identity implementation"; statement = "The external function must implement the checked source identity"; source = None}) in
      Mapping.entries (chosen (Mapping.make ~operations:[operation] ~representations:[])) in
  let mappings = chosen (Mapping.make_entries (views @ operations)) in
  let profile = chosen (Profile.parse (Source.make ~uri:"memory:///unsigned-identity.toml" ~version:0 {|version = 1
theories = ['RustUnsignedIdentity']
roots = ['RustUnsignedIdentity.keep4']
[targets.test]
profile = 'rust-2024-v1'
[targets.test.symbols.'RustUnsignedIdentity.keep4']
parameters = ['__graded_word_input']
[targets.test.symbols.'RustUnsignedIdentity.project4']
parameters = ['first_raw', 'second_raw']
|})) in
  let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts theory
      (List.map (fun name -> "RustUnsignedIdentity." ^ name) names) in
  let source = Functional_program.build theory (Plan.functional_selection plan) in
  if not (Functional_program.successful source) then failwith (String.concat "\n"
      (List.map Problem.text source.problems @ List.concat_map (fun (item : Functional_program.item) ->
          List.map Problem.text item.problems) source.items));
  check "actual source execution is checked before primitive storage lowering"
    (Result.is_ok (Functional_program.validate_execution source));
  let target = List.hd profile.targets in
  let target = {target with symbols = List.filter (fun (symbol : Profile.symbol) ->
      List.exists (fun (definition : Functional_program.definition) ->
          fst (Syntax.destruct_constant definition.code.source) = symbol.constant) source.order) target.symbols} in
  chosen (Functional_configuration.resolve ~contexts ~polymorphic_datatypes:true
      ~policy:Rust_functional.policy ~default_file:Rust_functional.default_file
      ~datatype_name:Rust_functional.datatype_name ~constructor_name:Rust_functional.constructor_name
      theory target source)
let generate input = chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None) (chosen (Rust_functional.lower Rust_backend.defaults input)))
let source_text candidate = String.concat "\n" (List.filter_map (fun (artifact : Native.artifact) ->
    if artifact.role = Source then Some artifact.contents else None) candidate.Native.artifacts)
let rec remove path = match (Unix.lstat path).st_kind with
  | Unix.S_DIR -> Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path); Unix.rmdir path
  | _ -> Unix.unlink path
let native ?client candidate =
  let directory = Filename.temp_file "graded-rust-unsigned-mapping-" "" in
  Sys.remove directory; Unix.mkdir directory 0o700;
  Fun.protect ~finally:(fun () -> remove directory) (fun () ->
      let artifact = List.find (fun (artifact : Native.artifact) -> artifact.path = "lib.rs") candidate.Native.artifacts in
      let file = Filename.concat directory "client.rs" and executable = Filename.concat directory "client" in
      (* This native client probe observes ordinary argument scheduling; it
         supplies scalar values and grants no source operation authority. *)
      let client = artifact.contents ^ Option.value ~default:{|
static CALLS: ::std::sync::atomic::AtomicUsize = ::std::sync::atomic::AtomicUsize::new(0);
fn observed(value: u32) -> u32 {
  CALLS.fetch_add(1, ::std::sync::atomic::Ordering::SeqCst);
  value
}
fn main() {
  for value in [0u32, 1, 15, 16, 31, 32, 524287, 524288, ::core::primitive::u32::MAX] {
  assert_eq!(keep4(value), value & 15);
  assert_eq!(again4(value), value & 15);
  assert_eq!(alias4(value), value & 15);
  assert_eq!(add4(value), value & 15);
  assert_eq!(keep5(value), value & 31);
  assert_eq!(keep19(value), value & 524287);
  assert_eq!(keep32(value), value);
  assert_eq!(project4(value, !value), value & 15);
  assert_eq!(right4(!value, value), value & 15);
  assert_eq!(middle5(!value, value, 0), value & 31);
  assert_eq!(second32(!value, value), value);
  }
  for value in [0u64, 1, 4294967295, 4294967296, ::core::primitive::u64::MAX] {
  assert_eq!(keep64(value), value);
  }
  CALLS.store(0, ::std::sync::atomic::Ordering::SeqCst);
  assert_eq!(project4(observed(31), observed(63)), 15);
  assert_eq!(CALLS.load(::std::sync::atomic::Ordering::SeqCst), 2);
}
|} client in
      Out_channel.with_open_bin file (fun output -> output_string output client);
      List.iter (fun optimization ->
          let compiled = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.) ~description:"checked scalar-view Rust client"
              ~program:(Native_compiler.rust ()) ~arguments:["--edition=2024"; "-C"; "opt-level=" ^ optimization;
                "-C"; "overflow-checks=yes"; "-o"; executable; file] () in
          if compiled.status <> Unix.WEXITED 0 then failwith compiled.output;
          let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.) ~description:"checked scalar-view native execution"
              ~program:executable ~arguments:[] () in
          if result.status <> Unix.WEXITED 0 then failwith result.output) ["0"; "3"])
let () =
  run "the fixture retains actual checked source view packages" (fun () ->
      let theory = (source_entry ()).theory in
      let packages = packages () in
      check "the selected library declares the five genuine widths"
        (List.sort compare (List.map (fun entry -> entry.Native_mapping_registry.width) packages) = [4; 5; 19; 32; 64]);
      List.iter (Native_mapping_registry.admit ~bound:World.intuitionistic (Theory.signature theory)) packages);
  run "checked generic views generate normalized native scalar identities" (fun () ->
      let input = input () in
      check "opaque source values do not acquire invented datatype metadata" (input.source.datatypes = []);
      let candidate = generate input in
      let text = source_text candidate in
      check "native storage uses the primitive integer types"
        (contains text ": u32" && contains text ": u64");
      check "source parameter configuration is preserved without helper-name capture"
        (contains text "__graded_word_input" && contains text "__graded_word_input & 15u32");
      check "retained source helper declarations and docs survive identity call elimination"
        (contains text "pub fn keep4" && contains text "pub fn again4" &&
         contains text "\nfn hidden4" && not (contains text "pub fn hidden4") &&
         contains text "Retain this private source helper and its original placement." &&
         contains text "Compose actual checked identity helpers without adding arithmetic.");
      check "ordinary helper aliases do not repeat boundary masks"
        (occurrences text " & " = 10 && not (contains text "keep4(value)") && not (contains text "hidden4(value)"));
      check "same-view projections retain configured names, documentation and once-only input masks"
        (contains text "first_raw: u32" && contains text "second_raw: u32" &&
         occurrences text "first_raw & 15u32" = 1 && occurrences text "second_raw & 15u32" = 0 &&
         contains text "Select the first supplied scalar" && contains text "pub fn right4" && contains text "pub fn middle5");
      check "full-width declarations have no redundant normalization"
        (not (contains text "4294967295u32") && not (contains text "18446744073709551615u64"));
      check "a misleading function name grants no arithmetic operation"
        (contains text "pub fn add4" && not (contains text "wrapping_add"));
      check "source comments remain available in the companion documentation"
        (List.exists (fun (artifact : Native.artifact) -> artifact.role = Documentation &&
           contains artifact.contents "Keep the four-bit source value." &&
           contains artifact.contents "The words of the width" &&
           contains artifact.contents "A 4-bit fixture view with explicit storage requests.") candidate.artifacts);
      native candidate);
  run "mixed views and multi-argument helper calls are ordinary scalar calls" (fun () ->
      let mixed = source_text (generate (input ~names:["mixed4"] ~widths:[4; 5] ())) in
      check "each view keeps its own storage, normalizing only used inputs"
        (contains mixed "pub fn mixed4" && contains mixed "left & 15u32" && not (contains mixed "& 31u32"));
      let computed = source_text (generate (input ~names:["computed4"] ~widths:[4] ())) in
      check "a multi-argument helper call keeps every supplied argument"
        (contains computed "project4(left, right)"));
  run "identity elimination preserves actual helper privacy and file boundaries" (fun () ->
      let input = input ~names:["again4"] () in
      let relocate change = {input with values = List.map (fun (binding : Layout.binding) ->
          if fst (Syntax.destruct_constant binding.constant) = "RustUnsignedIdentity.keep4" then
            {binding with destination = change binding.destination} else binding) input.values} in
      List.iter (fun (code, placed) ->
          check "a removed helper call still validates its requested boundary"
            (match Rust_functional.lower Rust_backend.defaults placed with Error problems ->
               List.exists (fun problem -> problem.Problem.code = code) problems | Ok _ -> false))
        [Problem.FunctionalVisibility, relocate (fun destination -> {destination with modules = ["hidden"]; visibility = Private});
         Problem.FunctionalUnitDependency, relocate (fun destination -> {destination with file = "helpers.rs"})]);
  run "an explicit operation boundary cannot become an inferred identity" (fun () ->
      match Rust_functional.lower Rust_backend.defaults (input ~names:["keep4"] ~override:true ()) with
      | Error problems -> check "the unsigned identity slice refuses the selected implementation boundary"
          (List.exists (fun problem -> problem.Problem.code = Problem.FunctionalMappingUnsigned) problems)
      | Ok _ -> check "an operation override must not be silently eliminated" false);
  run "an unrelated source declaration does not silently consume a selected view" (fun () ->
      match Rust_functional.lower Rust_backend.defaults (input ~names:["unrelated"] ~widths:[4] ()) with
      | Error problems -> check "the actual unused package and backend are reported at its selection"
          (List.exists (fun problem -> problem.Problem.code = Problem.FunctionalMappingUnsigned &&
              contains problem.message "for Rust is not used" && Option.is_some problem.primary) problems)
      | Ok _ -> check "an unused checked representation must be reported" false);
  run "an explicit opaque datatype layout is refused rather than silently dropped" (fun () ->
      let base = input ~names:["keep4"] ~widths:[4] () in
      let profile = chosen (Profile.parse (Source.make ~uri:"memory:///opaque-layout.toml" ~version:0 {|version = 1
theories = ['RustUnsignedIdentity']
roots = ['RustUnsignedIdentity.keep4']
[targets.test]
profile = 'rust-2024-v1'
[targets.test.datatypes.'word 4']
name = 'MappedWord'
|})) in
      let entry = source_entry () in
      match Functional_configuration.resolve ~contexts:(entry.theory :: List.map snd entry.dependencies)
          ~polymorphic_datatypes:true ~policy:Rust_functional.policy ~default_file:Rust_functional.default_file
          ~datatype_name:Rust_functional.datatype_name ~constructor_name:Rust_functional.constructor_name
          entry.theory (List.hd profile.targets) base.source with
      | Error problems -> check "unsupported primitive alias placement has the actual request location"
          (List.exists (fun problem -> problem.Problem.code = Problem.FunctionalLayout &&
              Option.is_some problem.primary) problems)
      | Ok _ -> check "primitive storage must not invent or discard a requested datatype declaration" false);
  run "a genuine nominal user view uses the same primitive mapping consumer" (fun () ->
      let loaded = Unsigned_fixture.load (Foundation.create (Bootstrap.create ())) in
      let theory = loaded.theory and contexts = loaded.theory :: List.map snd loaded.dependencies in
      let entry = Option.get (Option.bind
          (Target_mapping_registry.find (Theory.environment theory).target_mappings (Ident.of_string "UserUnsigned.channel_storage"))
          Native_unsigned_package.project) in
      let request = Native_mapping_registry.target entry ~backend:"rust" in
      let mappings = chosen (Mapping.make_entries [Mapping_unsigned.pack entry request]) in
      let profile = chosen (Profile.parse (Source.make ~uri:"memory:///nominal-user-view.toml" ~version:0 {|version = 1
theories = ['UserUnsigned']
roots = ['UserUnsigned.echo', 'UserUnsigned.echoed']
[targets.test]
profile = 'rust-2024-v1'
[targets.test.symbols.'UserUnsigned.echo']
modules = ['network']
[targets.test.symbols.'UserUnsigned.echoed']
modules = ['network']
|})) in
      let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts
          theory ["UserUnsigned.echo"; "UserUnsigned.echoed"] in
      let generated = Generation.build ~registry:Backend.defaults ~target:(List.hd profile.targets) theory plan in
      if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.problems));
      let candidate = Option.get generated.candidate in
      let text = source_text candidate in
      check "the actual nominal carrier and its backing field remain opaque"
        (Option.fold ~none:false ~some:(fun source -> source.Functional_program.datatypes = [] && source.constructors = []) generated.functional);
      check "native placement and source function documentation remain attached"
        (contains text "pub mod network" && contains text ": u32" &&
         contains text "Preserve the actual nominal user value." && contains text "ordinary user alias");
      check "a genuine user datatype receives no fabricated native constructor or alias"
        (not (contains text "Store") && not (contains text "type Channel") && occurrences text " & 31u32" = 2);
      check "actual user type and mapping package comments survive in the companion"
        (List.exists (fun (artifact : Native.artifact) -> artifact.role = Documentation &&
            contains artifact.contents "nominal user carrier" && contains artifact.contents "Channel identifiers use explicit") candidate.artifacts);
      check "the transported source certificate is closed and constructive"
        (Kernel.hypotheses entry.certificate.theorem = [] && Kernel.context entry.certificate.theorem = [] &&
         (Kernel.grade entry.certificate.theorem) = World.intuitionistic);
      check "both user roots retain serialized trace states"
        (List.for_all (fun name -> List.exists (fun (event : Functional_native.event) -> event.state = Serialized &&
             fst (Syntax.destruct_constant event.constant) = name) generated.native_states) ["UserUnsigned.echo"; "UserUnsigned.echoed"]);
      native ~client:{|fn main() {
  for input in [0u32, 1, 31, 32, 2147483648, ::core::primitive::u32::MAX] {
    assert_eq!(network::echo(input), input & 31);
    assert_eq!(network::echoed(input), input & 31);
  }
}
|} candidate);
  finish ()
