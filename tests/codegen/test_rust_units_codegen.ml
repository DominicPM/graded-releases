(** Independent Rust units preserve placement and reject actual linking needs. *)
open Graded
open Graded_codegen
open Check
open Codegen_check
let entry = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "RustUnits" ({|theory RustUnits where
import Data.Boolean.Basic
|} ^ Presentations.imports ^ {|open Data.Boolean.Basic
/// Preserve a truth value in its requested unit.
def identity : bool → bool where identity value = value
/// A branch with no dependency on another native unit.
def invert : bool → bool where invert value = (if value then False else True)
def delegate : bool → bool where delegate value = invert value
data label = Label
def tagged : label → label where tagged value = value
/// The first of eight truth values.
def first_of : bool → bool → bool → bool → bool → bool → bool → bool → bool where
  first_of a b c d e f g h = a
/// The last of eight truth values, through a call whose arguments are too
/// wide together for one line of a call.
def last_of : bool → bool → bool → bool → bool → bool → bool → bool → bool where
  last_of argument_1 argument_2 argument_3 argument_4 argument_5 argument_6 argument_7 argument_8 =
    first_of argument_8 argument_7 argument_6 argument_5 argument_4 argument_3 argument_2 argument_1
|})
let theory = entry.theory
let input roots rules =
  let contexts = theory :: List.map snd entry.dependencies in
  let plan = Plan.build ~mappings:(Presentations.mappings ~backend:"rust" theory [Presentations.boolean])
      ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts theory
      (List.map (fun name -> "RustUnits." ^ name) roots) in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let source = Functional_program.build theory (Plan.functional_selection plan) in
  let configuration = "version=1\ntheories=['RustUnits']\nroots=[" ^
      String.concat "," (List.map (fun name -> "'RustUnits." ^ name ^ "'") roots) ^
      "]\n[targets.rust]\nprofile='rust-2024-v1'\n" ^ rules in
  let target = List.hd (chosen (Profile.parse (Source.make ~uri:"memory:///rust-units.toml" ~version:0 configuration))).targets in
  chosen (Functional_configuration.resolve ~contexts ~polymorphic_datatypes:true ~policy:Rust_functional.policy
      ~default_file:Rust_functional.default_file ~datatype_name:Rust_functional.datatype_name
      ~constructor_name:Rust_functional.constructor_name theory target source)
let candidate input = chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None)
    (chosen (Rust_functional.lower Rust_backend.defaults input)))
let native checks candidate =
  Scratch.within "graded-independent-rust-" (fun directory ->
    List.iter (fun (artifact : Native.artifact) -> if artifact.role = Source then begin
        let client = Filename.concat directory artifact.path in
        Out_channel.with_open_bin client (fun output -> output_string output artifact.contents;
          output_string output ("\nfn main() { assert!(" ^ List.assoc artifact.path checks ^ "); }\n"));
        let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.)
            ~description:("independent Rust unit " ^ artifact.path) ~program:(Native_compiler.rust ())
            ~arguments:["--edition=2024"; "--crate-name";
              Filename.remove_extension (Filename.basename artifact.path);
              "-o"; client ^ ".client"; client] () in
        check ("actual independent compilation: " ^ result.output) (result.status = Unix.WEXITED 0);
        if result.status = Unix.WEXITED 0 then begin
          let run = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.)
              ~description:("independent Rust client " ^ artifact.path) ~program:(client ^ ".client") ~arguments:[] () in
          check ("actual independent client: " ^ run.output) (run.status = Unix.WEXITED 0)
        end
      end) candidate.Native.artifacts)
let () =
  run "independent Rust declarations retain their requested source files" (fun () ->
    let input = input ["identity"; "invert"] {|[targets.rust.symbols.'RustUnits.invert']
file='native.rs'
modules=['logic']
|} in
    let generated = candidate input in
    let sources = List.filter (fun (artifact : Native.artifact) -> artifact.role = Source) generated.artifacts in
    check "stable actual partition" (List.map (fun (artifact : Native.artifact) -> artifact.path) sources = ["lib.rs"; "native.rs"]);
    let main = List.find (fun (artifact : Native.artifact) -> artifact.path = "lib.rs") sources
    and other = List.find (fun (artifact : Native.artifact) -> artifact.path = "native.rs") sources in
    check "aliases and source docs stay in their allocated file"
      (contains main.contents "pub type Bool" && contains main.contents "requested unit" && not (contains other.contents "type Bool"));
    check "cross-file Boolean ABI uses the actual lawful primitive representation"
      (contains other.contents "pub fn invert(value: bool) -> bool");
    let commands = chosen (Rust_functional.build Rust_backend.defaults ~directory:"private-package" ~includes:[] ~edition:(Some "2024") generated.artifacts) in
    check "every source unit receives its own edition-pinned build command" (List.length commands = 2 &&
      List.for_all (fun (command : Native.command) -> List.mem "--edition=2024" command.arguments) commands);
    native ["lib.rs", "identity(true)"; "native.rs", "logic::invert(false)"] generated);
  run "Rust scopes names and modules separately in independent units" (fun () ->
    let generated = candidate (input ["identity"; "invert"] {|[targets.rust.symbols.'RustUnits.identity']
name='same'
modules=['scope']
[targets.rust.symbols.'RustUnits.invert']
name='same'
file='native.rs'
modules=['scope']
|}) in
    check "both independent declarations preserve the same explicit name"
      (List.filter (fun (artifact : Native.artifact) -> artifact.role = Source && contains artifact.contents "pub fn same") generated.artifacts |> List.length = 2);
    native ["lib.rs", "scope::same(true)"; "native.rs", "scope::same(false)"] generated);
  List.iter (fun (name, expected) -> run ("actual cross-unit " ^ name ^ " dependency is refused") (fun () ->
    let rules = Printf.sprintf "[targets.rust.symbols.'RustUnits.%s']\nfile='native.rs'\n" name in
    let input = input [name] rules in
    match Rust_functional.lower Rust_backend.defaults input with
    | Ok _ -> check "a missing cross-crate dependency cannot become a candidate" false
    | Error problems -> check "the diagnostic identifies the caller, dependency and both files"
        (List.exists (fun (problem : Problem.t) -> problem.code = Problem.FunctionalUnitDependency &&
          contains problem.message name && contains problem.message expected &&
          contains problem.message "native.rs" && contains problem.message "lib.rs") problems)))
    ["delegate", "invert"; "tagged", "Label"];
  run "a malformed form is refused before it is written" (fun () ->
    let program = chosen (Rust_functional.lower Rust_backend.defaults (input ["identity"] "")) in
    let definitions = List.map (fun (definition : Rust_ir.definition) -> {definition with body = Rust_ir.List_empty}) program.definitions in
    match Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None) {program with definitions} with
    | Ok _ -> check "a function of another result than its signature's cannot become a candidate" false
    | Error problems -> check "the refusal names the generated function, its file and its source, at its documentation"
        (match problems with
         | [{code = Problem.RustForm; message; primary = Some _; _}] ->
             List.for_all (contains message) ["function identity in lib.rs"; "for RustUnits.identity"; "a deque"]
         | _ -> false));
  run "use declarations are ordered as rustfmt orders them" (fun () ->
    let scope = Target_path.scope Rust ~declared:[] in
    (* Numbered names, underscores, case and nesting, which a plain
       comparison of spellings orders differently from rustfmt. *)
    List.iter (fun segments -> ignore (Target_path.render scope (Target_path.path Type segments)))
      [["crate"; "Resume10"]; ["crate"; "Resume9"]; ["crate"; "Resume1"]; ["crate"; "Resume01"];
       ["crate"; "Resume_1"]; ["crate"; "FooBar"]; ["crate"; "Foo_bar"]; ["crate"; "outer"; "Inner"];
       ["crate"; "outer2"; "Middle"]; ["crate"; "outer_x"; "Last"]; ["std"; "collections"; "VecDeque"]; ["core"; "cell"; "Cell"]];
    let declarations = String.concat "\n" (Target_path.imports scope) ^ "\n" in
    check ("every path needs its own import: " ^ declarations) (List.length (Target_path.imports scope) = 12);
    Native_client.rust_formatted declarations);
  run "short simple arguments too wide for one line share lines as rustfmt packs them" (fun () ->
    let generated = candidate (input ["last_of"] "") in
    let source = List.find (fun (artifact : Native.artifact) -> artifact.path = "lib.rs") generated.artifacts in
    check "the arguments share a line" (contains source.contents "argument_8, argument_7,");
    Native_client.rust_formatted source.contents);
  finish ()
