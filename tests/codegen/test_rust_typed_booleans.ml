(** Source-backed general typed Boolean lowering, with checked presented polarity. *)
open Graded
open Graded_codegen
open Check
let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
let contains text part =
  let rec search i = i + String.length part <= String.length text &&
    (String.sub text i (String.length part) = part || search (i + 1)) in search 0

(* [name] holds when [text] contains each of [declarations], each a whole
   declaration as generated; a failure prints them and the text, so that its
   cause can be read from the log. *)
let declares name text declarations =
  let missing = List.filter (fun declaration -> not (contains text declaration)) declarations in
  if missing <> [] then
    Printf.eprintf "%s: missing\n%s\nfrom the generated text\n%s\n%!" name (String.concat "\n" missing) text;
  check name (missing = [])
let fixture = {|theory TypedBooleans where
/// A source carrier deliberately unrelated to Boolean naming conventions.
data shade
  /// The dim source constructor.
  = Dim
  /// The lit source constructor.
  | Lit
def shade_constant : shade where shade_constant = Lit
/// Invert the admitted source constructor.
fun invert : shade → shade where
  invert Dim = Lit | invert Lit = Dim
/// Meet two source values.
fun both : shade → shade → shade where
  both Dim right = Dim | both Lit right = right
/// Join two source values.
fun either : shade → shade → shade where
  either Dim right = right | either Lit right = Lit
/// Choose one generic value without duplicating it.
fun choose : shade → α → α → α where
  choose Dim left right = right | choose Lit left right = left
/// A total source helper with an explicitly supplied external implementation.
def observe : shade → shade where observe value = value
/// The helper occurs in only one source branch.
fun lazy_both : shade → shade → shade where
  lazy_both Dim right = Dim | lazy_both Lit right = observe right
/// A lit shade holds.
fun lit : shade → prop where
  lit Dim = ⊥ | lit Lit = ⊤
/// A dim shade holds.
fun dim : shade → prop where
  dim Dim = ⊤ | dim Lit = ⊥
/// Shades are Rust Booleans, true when lit.
native_mapping lit_shade : shade where
  boolean Dim Lit
  reflection lit
  target rust boolean
/// Shades are Rust Booleans, true when dim.
native_mapping dim_shade : shade where
  boolean Lit Dim
  reflection dim
  target rust boolean
|}
let theory = (Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "TypedBooleans" fixture).theory
let roots = ["shade_constant"; "invert"; "both"; "either"; "choose"; "lazy_both"]
(* The plan's [selection] recovered afresh under replacement [mappings]: the
   recovered program holds only what its own mappings reach. *)
let mapped_input selection mappings (input : Functional_native.input) =
  let source = Functional_program.build ~world:input.source.world input.source.theory
      (Functional_program.with_mappings mappings selection) in
  check "replacement native mapping has a freshly checked source program" (Functional_program.successful source);
  {input with source; mappings}
let generate reversed =
  let configuration = chosen (Profile.parse (Source.make ~uri:"memory:///typed-booleans.toml" ~version:0
      ("version = 1\ntheories = ['TypedBooleans']\nroots = ['TypedBooleans.invert']\n[targets.test]\nprofile = 'rust-2024-v1'\n" ^
       String.concat "" (List.map (fun name -> "[targets.test.symbols.'TypedBooleans." ^ name ^ "']\nmodules = ['logic']\n") roots)))) in
  let target = List.hd configuration.targets in
  let operation = chosen (Mapping.external_operation (Theory.signature theory)
      ~source:(Kernel.make_constant (Theory.signature theory) ("TypedBooleans.observe", []))
      ~target:["crate"; "observed"] ~kind:Function
      ~contract:{label = "test observation"; statement = "The production implementation must be the same total pure identity as the checked source helper"; source = None}) in
  let mappings, target = Presentations.assemble ~base:(chosen (Mapping.make ~operations:[operation] ~representations:[]))
      ~backend:"rust" theory target [if reversed then "TypedBooleans.dim_shade" else "TypedBooleans.lit_shade"] in
  let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts:[theory]
      theory (List.map (fun name -> "TypedBooleans." ^ name) roots) in
  let source = Functional_program.build theory (Plan.functional_selection plan) in
  check "the actual general source program and its execution are checked"
    (Functional_program.successful source && Result.is_ok (Functional_program.validate_execution source));
  let input = chosen (Functional_configuration.resolve ~contexts:[theory] ~polymorphic_datatypes:true
      ~policy:Rust_functional.policy ~default_file:Rust_functional.default_file
      ~datatype_name:Rust_functional.datatype_name ~constructor_name:Rust_functional.constructor_name theory target source) in
  chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None) (chosen (Rust_functional.lower Rust_backend.defaults input)))
let rec remove path = match (Unix.lstat path).st_kind with
  | Unix.S_DIR -> Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path); Unix.rmdir path
  | _ -> Unix.unlink path
let run_native candidate reversed =
  let directory = Filename.temp_file "graded-typed-booleans-" "" in
  Sys.remove directory; Unix.mkdir directory 0o700;
  Fun.protect ~finally:(fun () -> remove directory) (fun () ->
      let text = String.concat "\n" (List.filter_map (fun (artifact : Native.artifact) ->
          if artifact.role = Source then Some artifact.contents else None) candidate.Native.artifacts) in
      (* This effectful compiler-client probe tests branch scheduling only. It
         deliberately does not certify the external operation's purity contract. *)
      let client = text ^ Printf.sprintf {|
static CALLS: ::std::sync::atomic::AtomicUsize = ::std::sync::atomic::AtomicUsize::new(0);
fn observed(value: bool) -> bool { CALLS.fetch_add(1, ::std::sync::atomic::Ordering::SeqCst); value }
struct NoClone(u32);
fn main() {
  let reversed = %b;
  for first in [false, true] { for second in [false, true] {
    assert_eq!(logic::invert(first), !first);
    assert_eq!(logic::both(first, second), if reversed { first || second } else { first && second });
    assert_eq!(logic::either(first, second), if reversed { first && second } else { first || second });
    let result = logic::choose(first, String::from("left"), String::from("right"));
    assert_eq!(result, if first != reversed { "left" } else { "right" });
    let selected = logic::choose(first, NoClone(7), NoClone(11));
    assert_eq!(selected.0, if first != reversed { 7 } else { 11 });
    CALLS.store(0, ::std::sync::atomic::Ordering::SeqCst);
    let result = logic::lazy_both(first, second);
    assert_eq!(result, if reversed { first || second } else { first && second });
    assert_eq!(CALLS.load(::std::sync::atomic::Ordering::SeqCst), if first != reversed { 1 } else { 0 });
  }}
}
|} reversed in
      let file = Filename.concat directory "client.rs" and executable = Filename.concat directory "client" in
      Out_channel.with_open_bin file (fun output -> output_string output client);
      let execute program arguments =
        let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.) ~description:"general typed Boolean client" ~program ~arguments () in
        if result.status <> Unix.WEXITED 0 then failwith (program ^ ": " ^ result.output) in
      List.iter (fun optimization ->
          execute (Native_compiler.rust ()) ["--edition=2024"; "--crate-name"; "graded_typed_boolean"; "-C"; "opt-level=" ^ optimization;
            "-C"; "overflow-checks=yes"; "-o"; executable; file];
          execute executable []) ["0"; "3"])
let () =
  run "actual constructor polarity selects lazy native Boolean idioms" (fun () ->
      List.iter (fun reversed ->
          let candidate = generate reversed in
          let text = String.concat "\n" (List.map (fun (artifact : Native.artifact) -> artifact.contents) candidate.artifacts) in
          check "a presented Boolean value is a native constant" (contains text "pub const SHADE_CONSTANT: bool = ");
          check "the presented host Boolean is used" (contains text "type Shade = bool;");
          (* Reversed, the source's admitted constructor is Rust's false, so each operation is its dual. *)
          let conjunction, disjunction = if reversed then "||", "&&" else "&&", "||" in
          let body name signature statement =
            Printf.sprintf "    pub fn %s(%s {\n        %s\n    }\n" name signature statement in
          declares "negation and both short-circuit operators are recovered" text
            [body "both" "shade: bool, right: bool) -> bool" ("shade " ^ conjunction ^ " right");
             body "either" "shade: bool, right: bool) -> bool" ("shade " ^ disjunction ^ " right");
             body "invert" "shade: bool) -> bool" "!shade";
             body "lazy_both" "shade: bool, right: bool) -> bool" ("shade " ^ conjunction ^ " super::observe(right)")];
          declares "generic branching is a lazy conditional" text
            [body "choose<T>" "shade: bool, left: T, right: T) -> T"
               (if reversed then "if shade { right } else { left }" else "if shade { left } else { right }")];
          check "no generic branch matches on a Boolean" (not (contains text "false =>"));
          check "public placement and original source documentation survive" (contains text "pub mod logic" && contains text "Choose one generic value without duplicating it.");
          check "source comments attach to native code and remain in the companion"
            (List.exists (fun (artifact : Native.artifact) -> artifact.role = Source && contains artifact.contents "/// Choose one generic value") candidate.artifacts &&
             List.exists (fun (artifact : Native.artifact) -> artifact.role = Documentation && contains artifact.contents "Choose one generic value") candidate.artifacts);
          check "the external implementation remains an explicit assumption"
            (List.exists (fun text -> contains text "same total pure identity") candidate.assumptions);
          check "mutually exclusive generic branches do not require Clone"
            (not (contains text "T: Clone"));
          run_native candidate reversed) [false; true]);
  run "actual source Boolean constants retain a value ABI and coherent helper reads" (fun () ->
      let entry = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "BooleanConstants" ({|theory BooleanConstants where
import Data.Boolean.Basic
import Language.Extraction.BooleanOperators
|} ^ Presentations.imports ^ {|open Data.Boolean.Basic
/// A documented native Boolean value.
def always : bool where always = True
def never : bool where never = False
def retained : bool where retained = always
def read : bool → bool where read value = (if value then retained else never)
def helper : bool → bool where helper value = value
/// This value requires a source helper call rather than a literal initializer.
def computed : bool where computed = helper True
/// A false Boolean holds.
fun inverted : bool → prop where
  inverted True = ⊥ | inverted False = ⊤
/// Booleans are Rust Booleans with their polarity reversed.
native_mapping reversed : bool where
  boolean True False
  reflection inverted
  target rust boolean
|}) in
      let theory = entry.theory in
      let contexts = theory :: List.map snd entry.dependencies in
      let profile = chosen (Profile.parse (Source.make ~uri:"memory:///boolean-constants.toml" ~version:0 {|version = 1
theories = ['BooleanConstants']
roots = ['BooleanConstants.always']
[targets.test]
profile = 'rust-2024-v1'
[targets.test.symbols.'BooleanConstants.always']
name = 'ALWAYS'
modules = ['logic']
|})) in
      List.iter (fun reversed ->
          let mappings, target = Presentations.assemble ~backend:"rust" theory (List.hd profile.targets)
              [if reversed then "BooleanConstants.reversed" else Presentations.boolean] in
          let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts
              theory ["BooleanConstants.always"; "BooleanConstants.never"; "BooleanConstants.retained"; "BooleanConstants.read"] in
          let source = Functional_program.build theory (Plan.functional_selection plan) in
          check "constant source execution is actually checked" (Functional_program.successful source &&
            Result.is_ok (Functional_program.validate_execution source));
          let input = chosen (Functional_configuration.resolve ~contexts ~polymorphic_datatypes:true
              ~policy:Rust_functional.policy ~default_file:Rust_functional.default_file
              ~datatype_name:Rust_functional.datatype_name ~constructor_name:Rust_functional.constructor_name theory target source) in
          let candidate = chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None)
              (chosen (Rust_functional.lower Rust_backend.defaults input))) in
          let text = String.concat "\n" (List.filter_map (fun (artifact : Native.artifact) ->
              if artifact.role = Source then Some artifact.contents else None) candidate.artifacts) in
          check "allocated explicit name, visibility, placement and docs stay attached"
            (contains text "pub const ALWAYS:" && contains text "pub mod logic" && contains text "/// A documented native Boolean value.");
          check "constant aliases use value references" (contains text "pub const RETAINED:" && not (contains text "ALWAYS()"));
          begin
            let directory = Filename.temp_file "graded-boolean-constant-" "" in
            Sys.remove directory; Unix.mkdir directory 0o700;
            Fun.protect ~finally:(fun () -> remove directory) (fun () ->
                let file = Filename.concat directory "client.rs" and executable = Filename.concat directory "client" in
                let client = text ^ Printf.sprintf {|
const SAVED: bool = logic::ALWAYS;
fn main() {
  let actual: bool = logic::ALWAYS;
  assert_eq!(actual, %b);
  assert_eq!(SAVED, actual);
  assert_eq!(RETAINED, actual);
  assert_eq!(NEVER, !actual);
  assert_eq!(read(true), true);
  assert_eq!(read(false), false);
}
|} (not reversed) in
                Out_channel.with_open_bin file (fun output -> output_string output client);
                List.iter (fun optimization ->
                    let compile = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.) ~description:"source Boolean constant ABI"
                        ~program:(Native_compiler.rust ()) ~arguments:["--edition=2024"; "-C"; "opt-level=" ^ optimization; "-o"; executable; file] () in
                    if compile.status <> Unix.WEXITED 0 then failwith compile.output;
                    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.) ~description:"source Boolean constant client"
                        ~program:executable ~arguments:[] () in
                    if result.status <> Unix.WEXITED 0 then failwith result.output) ["0"; "3"])
          end;
          let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts
              theory ["BooleanConstants.computed"] in
          let source = Functional_program.build theory (Plan.functional_selection plan) in
          let empty_target = {target with symbols = []} in
          let computed = chosen (Functional_configuration.resolve ~contexts ~polymorphic_datatypes:true
              ~policy:Rust_functional.policy ~default_file:Rust_functional.default_file
              ~datatype_name:Rust_functional.datatype_name ~constructor_name:Rust_functional.constructor_name theory empty_target source) in
          check "computed values fail precisely rather than silently changing to a function ABI"
            (match Rust_functional.lower Rust_backend.defaults computed with Error problems ->
               List.exists (fun problem -> problem.Problem.code = Problem.FunctionalConstant &&
                 Option.is_some problem.primary) problems | Ok _ -> false)) [false; true]);
  run "general Rust external scalar boundaries convert once and preserve native delegation" (fun () ->
      let entry = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "MappedBooleans" ({|theory MappedBooleans where
import Data.Boolean.Basic
import Language.Extraction.BooleanOperators
|} ^ Presentations.imports ^ {|open Data.Boolean.Basic
/// A represented Boolean constant.
def always : bool where always = True
def external_value : bool where external_value = True
/// This source value would decode another represented constant.
def dependent : bool where dependent = always
def identity : bool → bool where identity value = value
fun invert : bool → bool where invert True = False | invert False = True
def chained : bool → bool where chained value = invert (identity value)
def delegated : bool → bool → bool where delegated left right = (if left then right else False)
data other = Cold | Warm
def foreign : other → other where foreign value = value
fun warm : other → prop where
  warm Cold = ⊥ | warm Warm = ⊤
/// The second carrier is also a Rust Boolean, true when warm.
native_mapping other_boolean : other where
  boolean Cold Warm
  reflection warm
  target rust boolean
|}) in
      let theory = entry.theory and contexts = entry.theory :: List.map snd entry.dependencies in
      let boolean = Kernel.make_type (Theory.signature theory) ("Data.Boolean.Basic.bool", []) in
      let origin = Source.whole (Source.make ~uri:"memory:///represented.toml" ~version:0 "external scalar contract") in
      let contract = Mapping.{label = "scalar boundary"; statement = "Total pure inverse Boolean conversions and source-equivalent operations"; source = Some origin} in
      let representation constant_safe = chosen (Mapping.external_representation (Theory.signature theory)
          ~source_type:boolean ~target:["crate"; "Wrapped"] ~codecs:{Mapping.to_native = ["crate"; "encode"]; from_native = ["crate"; "decode"]; constant_safe} ~contract) in
      let source name = Kernel.make_constant (Theory.signature theory) ("MappedBooleans." ^ name, []) in
      let operation name target kind = chosen (Mapping.external_operation (Theory.signature theory)
          ~source:(source name) ~target:["crate"; target] ~kind ~contract) in
      let operations = [operation "delegated" "native_and" Mapping.Function; operation "external_value" "PROVIDED" Mapping.Constant] in
      let profile = chosen (Profile.parse (Source.make ~uri:"memory:///represented-layout.toml" ~version:0 {|version=1
theories=['MappedBooleans']
roots=['MappedBooleans.identity']
[targets.test]
profile='rust-2024-v1'
[targets.test.symbols.'MappedBooleans.always']
name='ALWAYS'
[targets.test.symbols.'MappedBooleans.foreign']
name='encode'
file='foreign.rs'
|})) in
      (* Every selection presents both carriers as the Rust Boolean. *)
      let presented base = Presentations.assemble ~base ~backend:"rust" theory (List.hd profile.targets)
          [Presentations.boolean; "MappedBooleans.other_boolean"] in
      let target = snd (presented Mapping.empty) in
      let make ~operations ~representations = fst (presented (chosen (Mapping.make ~operations ~representations))) in
      let mappings constant_safe = make ~operations ~representations:[representation constant_safe] in
      let roots = ["always"; "external_value"; "identity"; "chained"; "delegated"; "foreign"] in
      let selection, input =
        let plan = Plan.build ~mappings:(mappings true) ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts theory
            (List.map (fun name -> "MappedBooleans." ^ name) roots) in
        let selection = Plan.functional_selection plan in
        let source = Functional_program.build theory selection in
        check "mapped source execution remains actually checked" (Functional_program.successful source &&
          Result.is_ok (Functional_program.validate_execution source));
        selection, chosen (Functional_configuration.resolve ~contexts ~polymorphic_datatypes:true
            ~policy:Rust_functional.policy ~default_file:Rust_functional.default_file
            ~datatype_name:Rust_functional.datatype_name ~constructor_name:Rust_functional.constructor_name theory target source) in
      let module B = (val Option.get (Backend.find Backend.defaults "rust")) in
      let module G = (val Option.get B.generator) in
      let settings = chosen (B.settings ~profile:Compatibility.rust []) in
      let candidate = chosen (G.serialize settings ~linker:(fun _ -> None) (chosen (G.lower settings input))) in
      let text = String.concat "\n" (List.filter_map (fun (artifact : Native.artifact) ->
          if artifact.role = Source && artifact.path = "lib.rs" then Some artifact.contents else None) candidate.artifacts) in
      check "native operation arguments bypass representation roundtrips"
        (contains text " native_and(left, right)" && not (contains text "encode(native_and"));
      check "represented constants retain actual value ABI" (contains text "pub const ALWAYS: Wrapped = encode(true);");
      check "an unrelated generated codec spelling in an independent file stays legal"
        (List.exists (fun (artifact : Native.artifact) -> artifact.path = "foreign.rs" && contains artifact.contents "pub fn encode(") candidate.artifacts);
      let same_file = {input with values = List.map (fun (binding : Layout.binding) ->
          if Kernel.term_equal binding.constant (source "foreign") then
            {binding with destination = {binding.destination with file = "lib.rs"}} else binding) input.values} in
      check "the same generated codec spelling in a caller file is refused"
        (match G.lower settings same_file with Error problems -> List.exists (fun problem ->
            problem.Problem.code = Problem.MappingNamespace && Option.is_some problem.primary) problems | Ok _ -> false);
      let representations_only = make ~operations:[] ~representations:[representation true] in
      check "native callers cannot replace the checked source mapping selection"
        (match G.lower settings {input with mappings = representations_only} with Error problems ->
           List.exists (fun problem -> problem.Problem.code = Problem.MappingSelection &&
             Option.equal (fun a b -> Source.compare_range a b = 0) problem.primary (Some origin)) problems | Ok _ -> false);
      let only = chosen (G.serialize settings ~linker:(fun _ -> None)
          (chosen (G.lower settings (mapped_input selection representations_only input)))) in
      check "representation-only clients retain the handwritten-source/dependency notice"
        (List.exists (fun text -> contains text "External operation and representation implementations and their dependencies are supplied separately") only.assumptions);
      check "conversion obligations remain external assumptions"
        (List.exists (fun text -> contains text "Total pure inverse Boolean conversions") candidate.assumptions);
      check "unsafe constant constructors retain their located refusal"
        (match G.lower settings (mapped_input selection (mappings false) input) with Error problems ->
           List.exists (fun problem -> problem.Problem.code = Problem.MappingConstant &&
             Option.equal (fun a b -> Source.compare_range a b = 0) problem.primary (Some origin)) problems | Ok _ -> false);
      let override =
        let mappings = make ~operations:[List.nth operations 1] ~representations:[representation false] in
        let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts theory ["MappedBooleans.external_value"] in
        let source = Functional_program.build theory (Plan.functional_selection plan) in
        let input = chosen (Functional_configuration.resolve ~contexts ~polymorphic_datatypes:true
            ~policy:Rust_functional.policy ~default_file:Rust_functional.default_file
            ~datatype_name:Rust_functional.datatype_name ~constructor_name:Rust_functional.constructor_name theory {target with symbols = []; datatypes = []} source) in
        chosen (G.serialize settings ~linker:(fun _ -> None) (chosen (G.lower settings input))) in
      check "a direct native constant override needs no conversion constructor"
        (List.exists (fun (artifact : Native.artifact) -> contains artifact.contents
            "pub const EXTERNAL_VALUE: Wrapped = PROVIDED;") override.artifacts);
      let bad_representation path = chosen (Mapping.external_representation (Theory.signature theory)
          ~source_type:boolean ~target:["crate"; "Wrapped"] ~codecs:{Mapping.to_native = path; from_native = ["crate"; "decode"]; constant_safe = true} ~contract) in
      List.iter (fun (path, code) ->
          let mappings = make ~operations ~representations:[bad_representation path] in
          check "bad codec paths fail before producing native code with their contract origin"
            (match G.lower settings (mapped_input selection mappings input) with Error problems ->
               List.exists (fun problem -> problem.Problem.code = code &&
                 Option.equal (fun a b -> Source.compare_range a b = 0) problem.primary (Some origin)) problems | Ok _ -> false))
        [["encode"], Problem.MappingPath; ["crate"; "identity"], Problem.MappingNamespace];
      let dependent =
        let plan = Plan.build ~mappings:representations_only ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts theory ["MappedBooleans.dependent"] in
        let source = Functional_program.build theory (Plan.functional_selection plan) in
        chosen (Functional_configuration.resolve ~contexts ~polymorphic_datatypes:true
            ~policy:Rust_functional.policy ~default_file:Rust_functional.default_file
            ~datatype_name:Rust_functional.datatype_name ~constructor_name:Rust_functional.constructor_name
            theory {target with symbols = []; datatypes = []} source) in
      check "a constant-safe constructor does not silently promise a constant-safe decoder"
        (match G.lower settings dependent with Error problems -> List.exists (fun problem ->
            problem.Problem.code = Problem.FunctionalConstant && Option.is_some problem.primary) problems | Ok _ -> false);
      begin
        let directory = Filename.temp_file "graded-represented-boolean-" "" in
        Sys.remove directory; Unix.mkdir directory 0o700;
        Fun.protect ~finally:(fun () -> remove directory) (fun () ->
            let file = Filename.concat directory "client.rs" and executable = Filename.concat directory "client" in
            let client = text ^ {|
pub struct Wrapped(pub bool);
const fn encode(value: bool) -> Wrapped { Wrapped(value) }
fn decode(value: Wrapped) -> bool { value.0 }
fn native_and(left: Wrapped, right: Wrapped) -> Wrapped { Wrapped(left.0 && right.0) }
const PROVIDED: Wrapped = Wrapped(true);
const SAVED: Wrapped = ALWAYS;
fn main() {
  assert!(SAVED.0); assert!(ALWAYS.0); assert!(EXTERNAL_VALUE.0);
  for value in [false, true] {
    assert_eq!(identity(Wrapped(value)).0, value);
    assert_eq!(chained(Wrapped(value)).0, !value);
    for right in [false, true] { assert_eq!(delegated(Wrapped(value), Wrapped(right)).0, value && right); }
  }
}
|} in
            Out_channel.with_open_bin file (fun output -> output_string output client);
            let foreign = List.find (fun (artifact : Native.artifact) -> artifact.path = "foreign.rs") candidate.artifacts in
            let foreign_file = Filename.concat directory "foreign.rs" in
            Out_channel.with_open_bin foreign_file (fun output -> output_string output foreign.contents);
            let compile_foreign = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.) ~description:"independent codec-spelling Rust crate"
                ~program:(Native_compiler.rust ()) ~arguments:["--edition=2024"; "--crate-type=lib"; "-o"; Filename.concat directory "foreign.rlib"; foreign_file] () in
            if compile_foreign.status <> Unix.WEXITED 0 then failwith compile_foreign.output;
            List.iter (fun optimization ->
                let compile = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.) ~description:"represented scalar Rust client"
                    ~program:(Native_compiler.rust ()) ~arguments:["--edition=2024"; "-C"; "opt-level=" ^ optimization; "-o"; executable; file] () in
                if compile.status <> Unix.WEXITED 0 then failwith compile.output;
                let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.) ~description:"represented scalar runtime"
                    ~program:executable ~arguments:[] () in
                if result.status <> Unix.WEXITED 0 then failwith result.output) ["0"; "3"])
      end);
  finish ()
