(** Exact profile selectors keep source type and namespace identities. *)
open Graded
open Graded_codegen
open Check
module J = Graded_wire.Json
let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
let sources = [
  "MappingSelectorPrivate", {|theory MappingSelectorPrivate where
/// A hidden dependency.
def hidden : α → α where hidden value = value
|};
  "MappingSelectorFacade", {|theory MappingSelectorFacade where
import MappingSelectorPrivate
/// A public wrapper whose dependency remains private.
def visible : α → α where visible value = MappingSelectorPrivate.hidden value
|};
  "MappingSelectorLeft", {|theory MappingSelectorLeft where
data token = Left
def shared : α → α where shared value = value
|};
  "MappingSelectorRight", {|theory MappingSelectorRight where
data token = Right
def shared : α → α where shared value = value
|};
  "MappingSelectorScope", {|theory MappingSelectorScope where
import MappingInstancesExample
import MappingSelectorFacade
open import MappingSelectorLeft
open import MappingSelectorRight
|};
  "MappingInstancesExample", {|theory MappingInstancesExample where

/// Two distinct ground carriers for typed operation selection.
data flag = Off | On
data box α = Box α

/// One declaration instantiated at two actual helper types.
def poly : α → α where
  poly value = value

/// Use the flag instance without exposing the schematic helper.
def use_flag : flag → flag where
  use_flag value = poly value

/// A second use must select a distinct instantiated operation.
def use_box : box flag → box flag where
  use_box value = poly value
|};
]
let oracle_example body = {|theory MappingOracleExample where
open import MappingInstancesExample

/// A hint whose exported code need not agree with it.
def hint [oracle] : flag → flag where
  hint value = |} ^ body ^ {|

/// A use of the hint.
def use_hint : flag → flag where
  use_hint value = hint value
|}
let foundation = Foundation.create (Bootstrap.create ())
let entry =
  let workspace = Graded_editor.Workspace.create "../src/mathematics" in
  let read name = match List.assoc_opt (Theory_name.to_string name) sources with
    | None -> Graded_editor.Workspace.read workspace name
    | Some text -> Ok (Source.make ~uri:("memory:///" ^ Theory_name.to_string name ^ ".grd") ~version:0 text) in
  match Theory_loader.load (Theory_loader.create foundation) ~read (Theory_name.of_string "MappingSelectorScope") with
  | Ok (_, entry) -> entry | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)
let scope = entry.Theory_loader.theory
let theory = List.assoc (Theory_name.of_string "MappingInstancesExample") entry.dependencies
let selector instance = "MappingInstancesExample.poly : " ^ instance ^ " → " ^ instance
let flag = "MappingInstancesExample.flag"
let box = "MappingInstancesExample.box MappingInstancesExample.flag"
let selections = [selector flag; selector box]
let target ?(implicit = false) ?(literal = false) ?(selectors = selections) ?(layouts = []) profile path =
  let entries = List.map (fun selector ->
      let quoted = (if literal then "'" else "\"") ^ selector ^ (if literal then "'" else "\"") in
      let prefix = if implicit then "operations." ^ quoted ^ "." else "" in
      (if implicit then "" else "[targets.test.operations." ^ quoted ^ "]\n") ^
      prefix ^ "path = [" ^ String.concat ", " (List.map (Printf.sprintf "%S") path) ^ "]\n" ^
      prefix ^ "contract = \"Total pure identity at this exact source instance\"\n") selectors |> String.concat "" in
  let entries = entries ^ (List.map (fun (selector, fields) ->
      let quoted = (if literal then "'" else "\"") ^ selector ^ (if literal then "'" else "\"") in
      let prefix = if implicit then "symbols." ^ quoted ^ "." else "" in
      (if implicit then "" else "[targets.test.symbols." ^ quoted ^ "]\n") ^
      String.concat "" (List.map (fun (key, value) -> prefix ^ key ^ " = " ^ J.encode value ^ "\n") fields)) layouts |> String.concat "") in
  let text = Printf.sprintf {|version = 1
theories = ["MappingInstancesExample"]
roots = ["MappingInstancesExample.use_flag", "MappingInstancesExample.use_box"]
[targets.test]
profile = %S
|} profile ^ entries in
  List.hd (chosen (Profile.parse (Source.make ~uri:"memory:///typed-operations.toml" ~version:0 text))).targets
let profiles = [Compatibility.ocaml.id, ["Fun"; "id"]; Compatibility.rust.id, ["core"; "convert"; "identity"]]
let resolved target = Mapping_configuration.resolve theory target
let failure code = function Ok _ -> false | Error problems -> List.exists (fun problem -> problem.Problem.code = code) problems
let located ?(literal = false) expected = function Ok _ -> false | Error problems -> List.for_all (fun problem -> match problem.Problem.primary with
    | Some source -> Source.slice source = (if literal then "'" else "\"") ^ expected ^ (if literal then "'" else "\"") | None -> false) problems
let generation target =
  let mappings, target = chosen (Mapping_configuration.assemble theory target) in
  let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile:target.Profile.profile ~contexts:[theory] theory
      ["MappingInstancesExample.use_flag"; "MappingInstancesExample.use_box"] in
  Generation.build ~registry:Backend.defaults ~target theory plan
let generate target =
  let generated = generation target in
  if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.problems)); generated
let rec remove path = match (Unix.lstat path).st_kind with
  | Unix.S_DIR -> Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path); Unix.rmdir path
  | _ -> Unix.unlink path
let temporary action =
  let directory = Filename.temp_file "graded-typed-mapping-" "" in
  Sys.remove directory; Unix.mkdir directory 0o700;
  Fun.protect ~finally:(fun () -> remove directory) (fun () -> action directory)
let write path text = Out_channel.with_open_bin path (fun output -> output_string output text)
let execute program arguments =
  let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.) ~description:"typed mapping native client" ~program ~arguments () in
  if result.status <> Unix.WEXITED 0 then failwith (program ^ ": " ^ result.output)
let () =
  run "root selectors preserve exact declaration instances" (fun () ->
      let roots = selections in
      let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts:[theory] theory roots in
      check "both exact instances are selected" (Plan.successful plan && List.length plan.roots = 2 &&
          not (Kernel.term_equal (List.hd plan.roots) (List.hd (List.tl plan.roots))));
      let source = Functional_program.build theory (Plan.functional_selection plan) in
      check "both source instances are independently certified"
        (List.for_all (fun root -> List.exists (fun (item : Functional_program.item) ->
             Kernel.term_equal item.symbol.constant root && item.state = Source_certified) source.items) plan.roots);
      List.iter (fun (profile, path) ->
          let requested = target ~selectors:[] profile path in
          let mappings, requested = chosen (Mapping_configuration.assemble theory requested) in
          let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts:[theory] theory roots in
          let result = Generation.build ~registry:Backend.defaults ~target:requested theory plan in
          if not (Generation.successful result) then failwith (String.concat "\n" (List.map Problem.text result.problems))) profiles;
      let malformed = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts:[theory] theory
          ["MappingInstancesExample.poly :"] in
      check "malformed annotations cannot fall back to the declaration scheme"
        (List.exists (fun (problem : Problem.t) -> problem.code = Problem.RootInstance) (Plan.problems malformed));
      let mismatch = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts:[theory] theory
          ["MappingInstancesExample.poly : " ^ flag ^ " → " ^ box] in
      check "a non-instance is refused" (List.exists (fun (problem : Problem.t) ->
          problem.code = Problem.RootInstance) (Plan.problems mismatch)));
  run "typed selectors resolve distinct actual source instances" (fun () ->
      List.iter (fun (profile, path) ->
          List.iter (fun (implicit, literal) ->
              let target = target ~implicit ~literal profile path in
              let mappings = chosen (resolved target) in
              let operations = Mapping.operations mappings in
              check "two instances of one declared symbol coexist" (List.length operations = 2 &&
                  not (Kernel.term_equal (List.hd operations).source (List.hd (List.tl operations)).source));
              List.iter (fun (operation : Profile.operation) ->
                  check "selector and contract have separate exact source spans"
                    (Source.slice operation.selector_source = (if literal then "'" else "\"") ^ operation.source_name ^ (if literal then "'" else "\"")
                     && Source.compare_range operation.selector_source operation.source <> 0);
                  let mapped = List.find (fun (mapped : Mapping.operation) ->
                      mapped.contract.label = "test/operation/" ^ operation.source_name) operations in
                  check "contract provenance still points at the contract binding"
                    (match mapped.contract.source with Some source -> Source.compare_range source operation.source = 0 | None -> false)) target.operations;
              let report = Mapping.json mappings in
              check "reports expose the instantiated source types separately" (match J.member "operations" report with
                  | J.Array [a; b] -> J.member "sourceType" a <> J.member "sourceType" b | _ -> false)) [false, false; false, true; true, false; true, true]) profiles);
  run "bare operation names preserve their original schematic meaning" (fun () ->
      List.iter (fun (profile, path) ->
          let mappings = chosen (resolved (target ~selectors:["MappingInstancesExample.poly"] profile path)) in
          let expected = Kernel.make_constant (Theory.signature theory) ("MappingInstancesExample.poly", []) in
          check "bare source names do not acquire fresh parser type variables" (match Mapping.operations mappings with
              | [operation] -> Kernel.term_equal operation.source expected | _ -> false);
          let generated = generation (target ~selectors:["MappingInstancesExample.poly"] profile path) in
          check "a schematic mapping no root's instance calls is refused, not silently left unused"
            (not (Generation.successful generated)
             && List.exists (fun problem -> problem.Problem.code = Problem.MappingInstance) generated.problems)) profiles);
  run "malformed and non-instance annotations fail at the actual selector" (fun () ->
      let bad = ["MappingInstancesExample.poly :"; ": " ^ flag; "MappingInstancesExample.poly : (";
        "MappingInstancesExample.poly : " ^ flag ^ " → " ^ box] in
      List.iter (fun selected -> List.iter (fun (implicit, literal) ->
          let outcome = resolved (target ~implicit ~literal ~selectors:[selected] Compatibility.rust.id ["core"; "convert"; "identity"]) in
          check "invalid instances never fall back to the declaration scheme"
            (failure Problem.MappingInstance outcome && located ~literal selected outcome)) [false, false; false, true; true, false; true, true]) bad);
  run "typed aliases conflict by actual declaration and type identity" (fun () ->
      let alias = "poly : " ^ flag ^ " → " ^ flag in
      let outcome = resolved (target ~selectors:[selector flag; alias] Compatibility.rust.id ["core"; "convert"; "identity"]) in
      check "different spellings of the same actual instance conflict" (failure Problem.MappingConflict outcome));
  run "typed selectors preserve unknown-name and ambiguity refusals" (fun () ->
      List.iter (fun (selected, code) ->
          let target = target ~selectors:[selected] Compatibility.rust.id ["core"; "convert"; "identity"] in
          let outcome = Mapping_configuration.resolve scope target in
          check ("the ordinary nominal scope decides accessible declarations and types: " ^ selected ^
            (match outcome with Ok _ -> " (accepted)" | Error problems -> " (" ^ String.concat "; " (List.map Problem.text problems) ^ ")"))
            (failure code outcome && located selected outcome))
        ["MappingSelectorPrivate.missing : " ^ flag ^ " → " ^ flag, Problem.MappingSource;
         "shared : " ^ flag ^ " → " ^ flag, Problem.MappingSource;
         "MappingInstancesExample.poly : token → token", Problem.MappingInstance]);
  run "qualified nominal visibility does not recover hidden equation evidence" (fun () ->
      let selected = "MappingSelectorPrivate.hidden : " ^ flag ^ " → " ^ flag in
      let target = target ~selectors:[selected] Compatibility.rust.id ["core"; "convert"; "identity"] in
      let mappings = chosen (Mapping_configuration.resolve scope target) in
      check "qualified constants retain normal namespace visibility" (List.length (Mapping.operations mappings) = 1);
      let hidden = Equation_bundle.of_facts ~name:"hidden" scope
          ~constant:"MappingSelectorPrivate.hidden" ~facts:["MappingSelectorPrivate.hidden.def"] in
      check "a mapping supplies no missing theorem evidence" (failure Problem.EquationFact hidden));
  run "selector processing shares request cancellation and work bounds" (fun () ->
      let target = target Compatibility.rust.id ["core"; "convert"; "identity"] in
      let budget = Search_control.start {Search_control.default with max_steps = 1} in
      check "resource exhaustion is not an ordinary invalid selector"
        (try ignore (Mapping_configuration.resolve ~control:budget theory target); false with Search_control.Resource_limit _ -> true);
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      cancelled := true;
      check "cancellation does not become a profile error"
        (try ignore (Mapping_configuration.resolve ~control theory target); false with Search_control.Cancelled -> true));
  run "typed layout selectors keep exact origins and refuse invalid instances" (fun () ->
      List.iter (fun (implicit, literal) ->
          let layouts = [selector flag, ["parameters", J.Array [J.String "flag_value"]]] in
          let configured = target ~implicit ~literal ~selectors:[] ~layouts Compatibility.rust.id [] in
          let spec = List.hd configured.symbols in
          check "layout selectors and setting bindings retain separate spans"
            (Source.slice spec.selector_source = (if literal then "'" else "\"") ^ selector flag ^ (if literal then "'" else "\"")
             && Source.compare_range spec.source spec.selector_source <> 0);
          List.iter (fun selected ->
              let target = target ~implicit ~literal ~selectors:[]
                  ~layouts:[selected, ["parameters", J.Array [J.String "value"]]] Compatibility.rust.id [] in
              let generated = generation target in
              check "layout instance failures report the actual selector"
                (failure Problem.LayoutInstance (Error generated.problems)
                 && located ~literal selected (Error generated.problems)))
            ["MappingInstancesExample.poly :"; "MappingInstancesExample.poly : " ^ flag ^ " → " ^ box])
        [false, false; false, true; true, false; true, true]);
  run "layout setting failures preserve their own binding origins" (fun () ->
      List.iter (fun (profile, path) ->
          let configured = target ~selectors:[]
              ~layouts:[selector flag, ["parameters", J.Array []]] profile path in
          let spec = List.hd configured.symbols in
          let generated = generation configured in
          check "parameter errors point at the setting rather than the selector"
            (failure Problem.LayoutParameters (Error generated.problems)
             && List.for_all (fun problem -> match problem.Problem.primary with
                  | Some source -> Source.compare_range source spec.source = 0 | None -> false) generated.problems)) profiles);
  run "well-typed unused layout instances fail at their written selectors" (fun () ->
      List.iter (fun (profile, path) ->
          let selected = selector ("MappingInstancesExample.box (" ^ box ^ ")") in
          let generated = generation (target ~selectors:[] ~layouts:[selected, []] profile path) in
          check "a valid but unrecovered instance cannot silently disappear"
            (failure Problem.Layout (Error generated.problems) && located selected (Error generated.problems))) profiles);
  run "bare layouts still apply to all instances and overlap remains a refusal" (fun () ->
      List.iter (fun (profile, path) ->
          let broad = "MappingInstancesExample.poly", ["parameters", J.Array [J.String "copied_value"]] in
          let configured = target ~selectors:[] ~layouts:[broad] profile path in
          let generated = generate configured in
          let program = Option.get generated.functional in
          let input = chosen (if profile = Compatibility.ocaml.id then
              Functional_configuration.resolve ~polymorphic_datatypes:true ~policy:Ocaml_backend.policy
                ~default_file:"graded.ml" ~datatype_name:Ocaml_functional.datatype_name
                ~constructor_name:Ocaml_functional.constructor_name theory configured program
            else Functional_configuration.resolve ~polymorphic_datatypes:true ~separate_type_namespace:true
                ~policy:Rust_functional.policy ~default_file:"lib.rs" ~datatype_name:Rust_functional.datatype_name
                ~constructor_name:Rust_functional.constructor_name theory configured program) in
          (* Both instances share the generic definition planned beside
             them, whose item runs them and is named by the same rule. *)
          check "one bare layout names both helper instances and their generic item"
            (List.length input.parameters = 3 && List.for_all (fun (binding : Functional_native.parameter_binding) ->
                 binding.names = ["copied_value"]) input.parameters);
          let overlap = generation (target ~selectors:[]
              ~layouts:[broad; selector flag, ["parameters", J.Array [J.String "flag_value"]]] profile path) in
          check "specific selectors do not override a broad rule" (failure Problem.Layout (Error overlap.problems));
          let aliases = generation (target ~selectors:[]
              ~layouts:[selector flag, []; "poly : " ^ flag ^ " → " ^ flag, []] profile path) in
          check "typed layout aliases conflict by actual kernel identity" (failure Problem.Layout (Error aliases.problems))) profiles);
  run "two ground layout instances place and name parameters independently" (fun () ->
      List.iter (fun (profile, path) ->
          let flags, boxes = if profile = Compatibility.ocaml.id then "Flags", "Boxes" else "flags", "boxes" in
          let fields module_name parameter = ["name", J.String "copy"; "modules", J.Array [J.String module_name];
            "parameters", J.Array [J.String parameter]; "visibility", J.String "public"] in
          let layouts = [selector flag, fields flags "flag_value"; selector box, fields boxes "box_value"] in
          let generated = generate (target ~selectors:[] ~layouts profile path) in
          let candidate = Option.get generated.candidate in
          let contents = String.concat "\n" (List.map (fun (artifact : Native.artifact) -> artifact.contents) candidate.artifacts) in
          check "both requested parameter names reach the native bodies"
            (contains contents "flag_value" && contains contents "box_value");
          let bindings = List.filter (fun (binding : Layout.binding) -> binding.destination.name = "copy") generated.bindings in
          check "the two actual instances retain distinct requested modules"
            (List.length bindings = 2 && List.sort String.compare (List.map (fun (binding : Layout.binding) ->
                 String.concat "." binding.destination.modules) bindings) = List.sort String.compare [flags; boxes]);
          temporary (fun directory ->
              List.iter (fun (artifact : Native.artifact) -> write (Filename.concat directory artifact.path) artifact.contents) candidate.artifacts;
              let compiler = if profile = Compatibility.ocaml.id then Native_compiler.ocaml () else Native_compiler.rust () in
              let executable = Filename.concat directory "client" in
              if profile = Compatibility.rust.id then begin
                let client = Filename.concat directory "client.rs" in
                write client {|include!("lib.rs");
fn main() {
    assert!(matches!(flags::copy(Flag::On), Flag::On));
    assert!(matches!(boxes::copy(Box(Flag::Off)).0, Flag::Off));
    assert!(matches!(use_flag(Flag::Off), Flag::Off));
    assert!(matches!(use_box(Box(Flag::On)).0, Flag::On));
}
|};
                execute compiler ["--edition=2024"; client; "-o"; executable]
              end else begin
                let client = Filename.concat directory "client.ml" in
                write client {|let () =
  assert (Graded.Flags.copy Graded.On = Graded.On);
  assert (Graded.Boxes.copy (Graded.Box Graded.Off) = Graded.Box Graded.Off);
  assert (Graded.use_flag Graded.Off = Graded.Off);
  assert (Graded.use_box (Graded.Box Graded.On) = Graded.Box Graded.On)
|};
                List.iter (fun file -> execute compiler ["-I"; directory; "-c"; Filename.concat directory file])
                  ["graded.mli"; "graded.ml"; "client.ml"];
                execute compiler (["-I"; directory; "-o"; executable] @ List.map (Filename.concat directory) ["graded.cmo"; "client.cmo"])
              end;
              execute executable [])) profiles);
  run "multiple ground helper mappings compile and execute on both targets" (fun () ->
      List.iter (fun (profile, path) ->
          let target = target profile path in
          let generated = generate target in
          let candidate = Option.get generated.Generation.candidate in
          check "the generated contract report retains both selected types"
            (List.length (Mapping.operations generated.mappings) = 2
             && J.member "nativeModelChecked" (Generation.json generated) = J.Bool false);
          temporary (fun directory ->
              List.iter (fun (artifact : Native.artifact) -> write (Filename.concat directory artifact.path) artifact.contents) candidate.artifacts;
              Unix.mkdir (Filename.concat directory ".graded-build") 0o700;
              let compiler = if profile = Compatibility.ocaml.id then Native_compiler.ocaml () else Native_compiler.rust () in
              let validation = Native_validation.run ~compiler ~registry:Backend.defaults ~target ~directory generated in
              check "the selected compiler accepts both instantiated wrappers" validation.validated;
              let executable = Filename.concat directory "client" in
              if profile = Compatibility.rust.id then begin
                let client = Filename.concat directory "client.rs" in
                write client {|include!("lib.rs");
fn main() {
    assert!(matches!(use_flag(Flag::On), Flag::On));
    assert!(matches!(use_box(Box(Flag::Off)).0, Flag::Off));
}
|};
                execute compiler ["--edition=2024"; client; "-o"; executable]
              end else begin
                let client = Filename.concat directory "client.ml" in
                write client {|let () =
  assert (Graded.use_flag Graded.On = Graded.On);
  assert (Graded.use_box (Graded.Box Graded.Off) = Graded.Box Graded.Off)
|};
                List.iter (fun file -> execute compiler ["-I"; directory; "-c"; Filename.concat directory file])
                  ["graded.mli"; "graded.ml"; "client.ml"];
                execute compiler (["-I"; directory; "-o"; executable] @ List.map (Filename.concat directory) ["graded.cmo"; "client.cmo"])
              end;
              execute executable [])) profiles);
  run "an oracle mapping replaces only a declared oracle, under its own heading" (fun () ->
      let load body =
        let workspace = Graded_editor.Workspace.create "../src/mathematics" in
        let read name = match Theory_name.to_string name with
          | "MappingOracleExample" -> Ok (Source.make ~uri:"memory:///MappingOracleExample.grd" ~version:0 (oracle_example body))
          | written -> match List.assoc_opt written sources with
            | None -> Graded_editor.Workspace.read workspace name
            | Some text -> Ok (Source.make ~uri:("memory:///" ^ written ^ ".grd") ~version:0 text) in
        match Theory_loader.load (Theory_loader.create foundation) ~read (Theory_name.of_string "MappingOracleExample") with
        | Ok (_, entry) -> entry.Theory_loader.theory | Error diagnostic -> failwith (Diagnostic.to_string diagnostic) in
      let theory = load "value" in
      let oracle selected = List.hd (chosen (Profile.parse (Source.make ~uri:"memory:///oracle.toml" ~version:0
          (Printf.sprintf {|version = 1
theories = ["MappingOracleExample"]
roots = ["MappingOracleExample.use_hint"]
[targets.test]
profile = %S
[targets.test.oracles."%s"]
path = ["Fun", "id"]
contract = "Any flag is acceptable"
|} Compatibility.ocaml.id selected)))).targets in
      let refused = Mapping_configuration.resolve theory (oracle ("MappingInstancesExample.poly : " ^ flag ^ " → " ^ flag)) in
      check "an oracle mapping on a constant not declared an oracle is refused at its selector"
        (failure Problem.MappingOracle refused && located ("MappingInstancesExample.poly : " ^ flag ^ " → " ^ flag) refused);
      let mappings, target = chosen (Mapping_configuration.assemble theory (oracle "MappingOracleExample.hint")) in
      check "the oracle is selected in its role"
        (match Mapping.operations mappings with [operation] -> operation.role = Mapping.Oracle | _ -> false);
      check "the mapping report names the role"
        (match J.member "operations" (Mapping.json mappings) with
         | J.Array [operation] -> J.member "role" operation = J.String "oracle" | _ -> false);
      let assumptions = Native_assumptions.mappings mappings in
      check "the manifest lists the oracle under its own heading, without an implementation contract"
        (List.exists (fun text -> contains text "Oracles (no semantic contract)") assumptions
         && List.exists (fun text -> contains text "Any flag is acceptable") assumptions);
      let plan theory mappings = Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.ocaml.id
          ~contexts:[theory] theory ["MappingOracleExample.use_hint"] in
      let planned = plan theory mappings in
      let generated = Generation.build ~registry:Backend.defaults ~target theory planned in
      check "a use of the oracle is generated against the mapped code" (Generation.successful generated);
      let other = load "On" in
      let other_mappings = fst (chosen (Mapping_configuration.assemble other (oracle "MappingOracleExample.hint"))) in
      check "the export's digest covers the oracle's reference definition"
        (Source_semantics.digest theory planned <> Source_semantics.digest other (plan other other_mappings)));
  run "a generated file's header gives back the digest it records" (fun () ->
      let digest = String.make 64 'a' in
      let file digest = "(* " ^ String.concat "\n   " (Native_assumptions.header ~world:World.intuitionistic ~digest)
                        ^ " *)\n\nmodule Logic = struct end\n" in
      check "the recorded digest is read" (Native_assumptions.header_digest (file (Some digest)) = Some digest);
      check "a header without one gives none" (Native_assumptions.header_digest (file None) = None);
      check "a digest-like line outside the header is not the header's"
        (Native_assumptions.header_digest (file None ^ String.make 20 '\n'
                                           ^ "(* BLAKE2b-256 digest of the checked definitions and laws it implements:\n   "
                                           ^ digest ^ " *)\n") = None));
  finish ()
