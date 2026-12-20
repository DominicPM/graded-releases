(** Functional mappings preserve source checks and explicit external contracts. *)
open Graded
open Graded_codegen
open Check
module J = Graded_wire.Json
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let contains text part =
  let rec find index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || find (index + 1)) in find 0
let fixture = {|theory FunctionalMappingExample where

/// A carrier whose native representation remains generated.
data flag = Off | On

/// Preserve a flag through a replaceable first-order operation.
def identity : flag → flag where
  identity value = value

/// Keep the first input without inspecting the other input.
def first : flag → flag → flag where
  first left right = left

/// A generated caller still uses the placed helper declaration.
def wrapped : flag → flag where
  wrapped value = identity value

/// A nullary source value can delegate to an external value.
def always : flag where
  always = On

/// A nullary source value can instead delegate to a native function call.
def factory : flag where
  factory = Off

/// An explicit callable boundary requires a separate representation.
def apply : (flag → flag) → flag → flag where
  apply operation value = operation value

/// Returning a function does not expose a native argument boundary.
def return_identity : flag → flag → flag where
  return_identity ignored = identity

/// Separate actual polymorphic instances retain their type identities.
def poly : α → α where
  poly value = value

/// A tautology is not an operational implementation of identity.
lemma identity_loop:
  shows identity value = identity value
by simp
|}
let theory = (Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "FunctionalMappingExample" fixture).theory
let signature = Theory.signature theory
let source name = Kernel.make_constant signature ("FunctionalMappingExample." ^ name, [])
let contract name = Mapping.{label = "functional/" ^ name;
  statement = "Total pure implementation of this actual source declaration in argument order using the generated representations";
  source = None}
let operation name path kind = chosen (Mapping.external_operation signature ~source:(source name) ~target:path ~kind ~contract:(contract name))
let package operations = chosen (Mapping.make ~operations ~representations:[])
let target ?(extra = "") profile =
  let configuration = chosen (Profile.parse (Source.make ~uri:"memory:///functional-mapping.toml" ~version:0
    (Printf.sprintf {|version = 1
theories = ["FunctionalMappingExample"]
roots = ["FunctionalMappingExample.identity"]
[targets.test]
profile = %S
|} profile ^ extra))) in List.hd configuration.targets
let generate ?(mappings = Mapping.empty) ?(implementations = Equation_bundle.empty) target names =
  let mappings, target = chosen (Mapping_configuration.assemble ~base:mappings theory target) in
  let plan = Plan.build ~implementations ~mappings ~registry:Backend.defaults ~profile:target.Profile.profile ~contexts:[theory]
      theory (List.map (fun name -> "FunctionalMappingExample." ^ name) names) in
  Generation.build ~registry:Backend.defaults ~target theory plan
let candidate generated =
  if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.Generation.problems));
  Option.get generated.candidate
let refused code generated = Option.is_none generated.Generation.candidate &&
  List.exists (fun problem -> problem.Problem.code = code) generated.problems
let text candidate = String.concat "\n" (List.map (fun (artifact : Native.artifact) -> artifact.contents) candidate.Native.artifacts)
let profiles = [Compatibility.ocaml.id, ["Fun"; "id"]; Compatibility.rust.id, ["core"; "convert"; "identity"]]
let rec remove path = match (Unix.lstat path).st_kind with
  | Unix.S_DIR -> Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path); Unix.rmdir path
  | _ -> Unix.unlink path
let temporary action =
  let directory = Filename.temp_file "graded-functional-mapping-" "" in
  Sys.remove directory; Unix.mkdir directory 0o700;
  Fun.protect ~finally:(fun () -> remove directory) (fun () -> action directory)
let write path text = Out_channel.with_open_bin path (fun output -> output_string output text)
let execute program arguments =
  let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.) ~description:"native mapped functional client"
      ~program ~arguments () in
  if result.status <> Unix.WEXITED 0 then failwith (program ^ ": " ^ result.output)
let stage directory candidate =
  List.iter (fun (artifact : Native.artifact) -> write (Filename.concat directory artifact.path) artifact.contents) candidate.Native.artifacts;
  Unix.mkdir (Filename.concat directory ".graded-build") 0o700
let ocaml_compiler () = Native_compiler.ocaml ()
let roots = ["identity"; "first"; "wrapped"; "always"; "factory"; "poly"]
let rust_mappings = package [operation "identity" ["core"; "convert"; "identity"] Function;
  operation "poly" ["core"; "convert"; "identity"] Function;
  operation "first" ["crate"; "handwritten"; "first"] Function;
  operation "always" ["crate"; "handwritten"; "ON"] Constant;
  operation "factory" ["crate"; "handwritten"; "make"] Function]
let ocaml_mappings = package [operation "identity" ["Fun"; "id"] Function;
  operation "poly" ["Fun"; "id"] Function;
  operation "first" ["Handwritten"; "first"] Function;
  operation "always" ["Handwritten"; "always"] Constant;
  operation "factory" ["Handwritten"; "make"] Function]
let () =
  run "functional roots and helpers delegate under explicit operation contracts" (fun () ->
      List.iter (fun (profile, path) ->
          let mappings = package [operation "identity" path Function] in
          let generated = generate ~mappings (target profile) ["wrapped"] in
          let native = candidate generated in
          check "a mapped helper keeps source proof and explicit contract provenance"
            (Functional_program.successful (Option.get generated.functional)
             && List.mem (Mapping.obligation (contract "identity")) native.assumptions
             && List.length (Mapping.operations generated.mappings) = 1);
          check "source documentation follows the delegated helper"
            (contains (text native) "Preserve a flag through a replaceable first-order operation.");
          check "a mapped helper keeps its requested private audience"
            (if profile = Compatibility.ocaml.id then
               let interface = List.find (fun (artifact : Native.artifact) -> artifact.role = Native.Interface) native.artifacts in
               not (contains interface.contents "val identity") && contains interface.contents "val wrapped"
             else not (contains (text native) "pub fn identity") && contains (text native) "pub fn wrapped");
          check "mapping cannot claim a native or serialized-byte certificate"
            (let report = Generation.json generated in J.member "mappings" report <> J.Null
             && J.member "sourceCertified" report = J.Bool true
             && J.member "nativeModelChecked" report = J.Bool false
             && J.member "serializedBytesChecked" report = J.Bool false)) profiles);
  run "profile operations reach functional generation with real source positions" (fun () ->
      List.iter (fun (profile, path) ->
          let extra = Printf.sprintf {|[targets.test.operations."FunctionalMappingExample.identity"]
path = [%s]
contract = "A total pure identity over the generated carrier"
|} (String.concat ", " (List.map (Printf.sprintf "%S") path)) in
          let generated = generate (target ~extra profile) ["identity"] in
          ignore (candidate generated);
          let configured = target ~extra profile in
          let empty_plan = Plan.build ~registry:Backend.defaults ~profile ~contexts:[theory]
              theory ["FunctionalMappingExample.identity"] in
          List.iter (fun plan ->
              let unresolved = Generation.build ~registry:Backend.defaults ~target:configured theory plan in
              check "pending mappings cannot bypass either an empty or an existing selection"
                (refused Problem.MappingConfiguration unresolved &&
                 List.exists (fun problem -> Option.is_some problem.Problem.primary) unresolved.problems)) [empty_plan; generated.plan];
          check "resolved profile mapping retains its configuration origin"
            (match Mapping.operations generated.mappings with [operation] -> Option.is_some operation.contract.source | _ -> false)) profiles);
  run "profile aliases and API packages conflict after actual nominal resolution" (fun () ->
      List.iter (fun (profile, path) ->
          let extra = Printf.sprintf {|[targets.test.operations."identity"]
path = [%s]
contract = "Another implementation of the same declared constant"
|} (String.concat ", " (List.map (Printf.sprintf "%S") path)) in
          let configured = Mapping_configuration.resolve ~base:(package [operation "identity" path Function])
              theory (target ~extra profile) in
          check "a duplicate selected operation is refused at the profile entry"
            (match configured with Error problems ->
               List.exists (fun problem -> problem.Problem.code = Problem.MappingConflict &&
                 Option.is_some problem.primary) problems | Ok _ -> false)) profiles);
  run "unused and different typed instances never silently disappear" (fun () ->
      List.iter (fun (profile, path) ->
          check "unselected operation is refused"
            (refused Problem.MappingUnused (generate ~mappings:(package [operation "first" path Function]) (target profile) ["identity"]));
          let flag = Kernel.make_type signature ("FunctionalMappingExample.flag", []) in
          let variable = Kernel.to_type_variable (List.hd (Kernel.type_variables (Kernel.type_of (source "poly")))) in
          let actual = Kernel.make_constant signature ("FunctionalMappingExample.poly", [flag, variable]) in
          let mapped = chosen (Mapping.external_operation signature ~source:actual ~target:path ~kind:Function ~contract:(contract "poly")) in
          check "ground and schematic constants retain separate identities"
            (refused Problem.MappingInstance (generate ~mappings:(package [mapped]) (target profile) ["poly"]))) profiles);
  run "independently declared same-named constants do not acquire mappings" (fun () ->
      let foreign = (Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "FunctionalMappingExample" fixture).theory in
      let foreign_signature = Theory.signature foreign in
      let foreign_source = Kernel.make_constant foreign_signature ("FunctionalMappingExample.identity", []) in
      List.iter (fun (profile, path) ->
          let mapped = chosen (Mapping.external_operation foreign_signature ~source:foreign_source ~target:path ~kind:Function
              ~contract:(contract "foreign")) in
          check "actual declaration identity wins over the printed source name"
            (refused Problem.MappingEvidence (generate ~mappings:(package [mapped]) (target profile) ["identity"]))) profiles);
  run "callable boundaries and external type conversions require separate accounts" (fun () ->
      List.iter (fun (profile, path) ->
          List.iter (fun name -> check (name ^ " needs a callable boundary representation")
              (refused Problem.MappingCallable (generate ~mappings:(package [operation name path Function]) (target profile) [name])))
            ["apply"; "return_identity"];
          let flag = Kernel.make_type signature ("FunctionalMappingExample.flag", []) in
          let representation = chosen (Mapping.external_representation signature ~source_type:flag ~target:["Native"; "flag"]
              ~codecs:{Mapping.to_native = ["Native"; "encode"]; from_native = ["Native"; "decode"]; constant_safe = false} ~contract:(contract "flag")) in
          let mappings = chosen (Mapping.make ~operations:[] ~representations:[representation]) in
          check "a conversion contract cannot replace missing functional representation evidence"
            (refused Problem.FunctionalMappingRepresentation (generate ~mappings (target profile) ["identity"]))) profiles);
  run "external mappings cannot bypass selected-program operational admission" (fun () ->
      let bundle = chosen (Equation_bundle.of_facts ~name:"loop" theory ~constant:"FunctionalMappingExample.identity"
          ~facts:["FunctionalMappingExample.identity_loop"]) in
      let implementations = chosen (Equation_bundle.select [bundle]) in
      List.iter (fun (profile, path) ->
          let generated = generate ~implementations ~mappings:(package [operation "identity" path Function]) (target profile) ["identity"] in
          check "a self-equality stays refused even with an external implementation"
            (Option.is_none generated.candidate && List.exists (fun problem ->
              String.starts_with ~prefix:"export.recursion." (Problem.code_name problem.Problem.code)) generated.problems)) profiles);
  run "backend-owned path and namespace policy refuses misleading delegation" (fun () ->
      check "Rust relative paths cannot capture generated locals"
        (refused Problem.MappingPath (generate ~mappings:(package [operation "identity" ["self"; "identity"] Function])
            (target Compatibility.rust.id) ["identity"]));
      check "Rust generated wrappers cannot masquerade as external implementations"
        (refused Problem.MappingNamespace (generate ~mappings:(package [operation "identity" ["crate"; "identity"] Function])
            (target Compatibility.rust.id) ["identity"]));
      let extra = {|[targets.test.symbols."FunctionalMappingExample.identity"]
modules = ["Fun"]
|} in
      check "OCaml generated modules cannot shadow a configured external module"
        (refused Problem.MappingNamespace (generate ~mappings:(package [operation "identity" ["Fun"; "id"] Function])
            (target ~extra Compatibility.ocaml.id) ["identity"])));
  run "stdlib-only mappings validate without handwritten native dependencies" (fun () ->
      List.iter (fun (profile, path) -> temporary (fun directory ->
          let target = target profile in
          let generated = generate ~mappings:(package [operation "identity" path Function]) target ["wrapped"] in
          stage directory (candidate generated);
          let compiler = if profile = Compatibility.ocaml.id then ocaml_compiler () else Native_compiler.rust () in
          let validation = Native_validation.run ~compiler ~registry:Backend.defaults ~target ~directory generated in
          check "the actual selected compiler accepts the stdlib-only generated candidate"
            (validation.validated && List.for_all (fun (execution : Native_validation.execution) -> execution.succeeded) validation.executions);
          check "native compiler acceptance carries no source/native-byte proof authority"
            (J.member "certified" (Native_validation.json validation) = J.Bool false))) profiles);
  run "validation reports an absent handwritten implementation without discovering source" (fun () ->
      List.iter (fun (profile, path) -> temporary (fun directory ->
          let target = target profile in
          let generated = generate ~mappings:(package [operation "identity" path Function]) target ["identity"] in
          stage directory (candidate generated);
          let compiler = if profile = Compatibility.ocaml.id then ocaml_compiler () else Native_compiler.rust () in
          let validation = Native_validation.run ~compiler ~registry:Backend.defaults ~target ~directory generated in
          check "missing external code is an actual recorded compiler failure"
            (not validation.validated
             && List.exists (fun problem -> problem.Problem.code = Problem.CompilerBuild) validation.problems
             && List.exists (fun (execution : Native_validation.execution) ->
                 not execution.succeeded && String.length execution.output > 0) validation.executions)))
        [Compatibility.ocaml.id, ["Handwritten"; "identity"]; Compatibility.rust.id, ["crate"; "handwritten"; "identity"]]);
  run "validation compiles against handwritten interfaces only in the directories it is given" (fun () ->
      temporary (fun directory -> temporary (fun runtime ->
          let ocaml = target Compatibility.ocaml.id in
          let generated = generate ~mappings:(package [operation "identity" ["Handwritten"; "identity"] Function]) ocaml ["identity"] in
          stage directory (candidate generated);
          let compiler = ocaml_compiler () in
          write (Filename.concat runtime "handwritten.mli") "val identity : 'a -> 'a\n";
          execute compiler ["-c"; Filename.concat runtime "handwritten.mli"];
          let validation = Native_validation.run ~compiler ~includes:[runtime] ~registry:Backend.defaults ~target:ocaml ~directory generated in
          check "an OCaml unit naming a handwritten module compiles against its interface in a given directory"
            (validation.validated && validation.executions <> [] && List.for_all (fun (execution : Native_validation.execution) ->
                 execution.succeeded && List.mem runtime execution.arguments) validation.executions);
          let rust = target Compatibility.rust.id in
          let generated = generate ~mappings:(package [operation "identity" ["handwritten"; "identity"] Function]) rust ["identity"] in
          let compiler = Native_compiler.rust () in
          write (Filename.concat runtime "handwritten.rs") "pub fn identity<T>(value: T) -> T {\n    value\n}\n";
          execute compiler ["--edition=2024"; "--crate-type=lib"; "--crate-name"; "handwritten"; "--out-dir"; runtime;
                            Filename.concat runtime "handwritten.rs"];
          temporary (fun directory ->
              stage directory (candidate generated);
              let validation = Native_validation.run ~compiler ~includes:[runtime] ~registry:Backend.defaults
                  ~target:rust ~directory generated in
              let crate = "handwritten=" ^ Filename.concat runtime "libhandwritten.rlib" in
              check "a Rust unit naming a handwritten crate compiles against its library in a given directory"
                (validation.validated && validation.executions <> [] && List.for_all (fun (execution : Native_validation.execution) ->
                     execution.succeeded && List.mem crate execution.arguments) validation.executions)))));
  run "native Rust clients consume first-order ADT functions and values" (fun () ->
      let native = candidate (generate ~mappings:rust_mappings (target Compatibility.rust.id) roots) in
      check "nullary function and value delegation remain distinct"
        (contains (text native) " handwritten::make()" && contains (text native) " handwritten::ON");
      temporary (fun directory ->
          List.iter (fun (artifact : Native.artifact) -> write (Filename.concat directory artifact.path) artifact.contents) native.artifacts;
          let client = Filename.concat directory "client.rs" in
          write client {|include!("lib.rs");
mod handwritten {
    use crate::Flag;
    pub fn first(left: Flag, _right: Flag) -> Flag { left }
    pub const ON: Flag = Flag::On;
    pub fn make() -> Flag { Flag::Off }
}
fn main() {
    assert!(matches!(identity(Flag::On), Flag::On));
    assert!(matches!(wrapped(Flag::Off), Flag::Off));
    assert!(matches!(first(Flag::On, Flag::Off), Flag::On));
    assert!(matches!(always(), Flag::On));
    assert!(matches!(factory(), Flag::Off));
    struct MoveOnly(String);
    assert_eq!(poly(MoveOnly("owned".to_owned())).0, "owned");
}
|};
          let executable = Filename.concat directory "client" in
          execute (Native_compiler.rust ()) ["--edition=2024"; client; "-o"; executable]; execute executable []));
  run "native OCaml clients consume mapped functions and constants across units" (fun () ->
      let extra = {|[targets.test.datatypes."FunctionalMappingExample.flag"]
file = "model.ml"
name = "flag"
|} ^ String.concat "" (List.map (fun name -> Printf.sprintf {|[targets.test.symbols."FunctionalMappingExample.%s"]
file = "api.ml"
|} name) roots) in
      let native = candidate (generate ~mappings:ocaml_mappings (target ~extra Compatibility.ocaml.id) roots) in
      check "nullary OCaml functions use unit while values remain references"
        (contains (text native) "Handwritten.make ()" && contains (text native) "Handwritten.always");
      temporary (fun directory ->
          List.iter (fun (artifact : Native.artifact) -> write (Filename.concat directory artifact.path) artifact.contents) native.artifacts;
          write (Filename.concat directory "handwritten.ml") "let first left _right = left\nlet always = Model.On\nlet make () = Model.Off\n";
          write (Filename.concat directory "client.ml") {|let () =
  assert (Api.identity Model.On = Model.On);
  assert (Api.wrapped Model.Off = Model.Off);
  assert (Api.first Model.On Model.Off = Model.On);
  assert (Api.always = Model.On);
  assert (Api.factory = Model.Off);
  assert (Api.poly [1; 2; 3] = [1; 2; 3])
|};
          let compiler = ocaml_compiler () in
          List.iter (fun file -> execute compiler ["-I"; directory; "-c"; Filename.concat directory file])
            ["model.mli"; "model.ml"; "handwritten.ml"; "api.mli"; "api.ml"; "client.ml"];
          let executable = Filename.concat directory "client" in
          execute compiler (["-I"; directory; "-o"; executable] @ List.map (Filename.concat directory)
            ["model.cmo"; "handwritten.cmo"; "api.cmo"; "client.cmo"]);
          execute executable []));
  finish ()
