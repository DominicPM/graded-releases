(** Optional values are presented as the target's own option type. *)
open Graded
open Graded_codegen
open Check
let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
let theory = (Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "OptionClient" ({|theory OptionClient where
open import Data.Maybe.Basic
|} ^ Presentations.imports ^ {|data flag = Off | On
/// The first present value.
fun first_present : maybe flag → maybe flag → maybe flag where
  first_present Nothing second = second |
  first_present (Just value) second = Just value
/// Two layers of optional values.
def wrap_twice : flag → maybe (maybe flag) where wrap_twice value = Just (Just value)
fun flatten : maybe (maybe flag) → maybe flag where
  flatten Nothing = Nothing |
  flatten (Just inner) = inner
/// Whether any value is present, at every element type.
fun present : maybe α → flag where
  present Nothing = Off |
  present (Just value) = On
fun or_else : flag → maybe flag → flag where
  or_else fallback Nothing = fallback |
  or_else fallback (Just value) = value
/// A reading whose sample may be missing.
structure reading = sensor : flag, sample : maybe flag
def sample_or : flag → reading → flag where sample_or fallback value = or_else fallback (sample value)
/// An optional reply, presented as an option only on request.
data reply = Silent | Said flag
def echo : flag → reply where echo value = Said value
fun heard : reply → flag where
  heard Silent = Off |
  heard (Said value) = value
/// A reply is each target's own option of a flag.
native_mapping reply : reply where
  option Silent Said
  target rust option
  target ocaml option
|})).theory
let roots = ["first_present"; "wrap_twice"; "flatten"; "present"; "sample_or"; "echo"; "heard"]
let backend profile = if profile = Compatibility.rust.id then "rust" else "ocaml"
let plan ?(presentations = [Presentations.option; "OptionClient.reply"]) profile names =
  Plan.build ~mappings:(Presentations.mappings ~backend:(backend profile) theory presentations)
    ~registry:Backend.defaults ~profile ~contexts:[theory] theory (List.map (fun name -> "OptionClient." ^ name) names)
let target ?(layout = "") profile =
  chosen (Profile.parse (Source.make ~uri:"memory:///option-client.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["OptionClient"]
roots = ["OptionClient.echo"]
[targets.test]
profile = %S
%s|} profile layout))) |> fun configuration -> List.hd configuration.targets
let generate ?presentations ?layout profile names =
  let plan = plan ?presentations profile names in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  Generation.build ~registry:Backend.defaults ~target:(target ?layout profile) theory plan
let contains text part =
  let rec find index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || find (index + 1)) in find 0
let native_client profile (candidate : Native.candidate) =
  let directory = Filename.temp_file "graded-option-client-" "" in
  Sys.remove directory; Unix.mkdir directory 0o700;
  let write name text = Out_channel.with_open_bin (Filename.concat directory name) (fun output -> output_string output text) in
  let execute program arguments =
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.)
        ~description:"native option client" ~program ~arguments () in
    if result.status <> Unix.WEXITED 0 then failwith (program ^ ": " ^ result.output) in
  Fun.protect ~finally:(fun () -> Array.iter (fun name -> Sys.remove (Filename.concat directory name))
      (Sys.readdir directory); Unix.rmdir directory) (fun () ->
    List.iter (fun (artifact : Native.artifact) -> write artifact.path artifact.contents) candidate.artifacts;
    let source = List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts in
    let executable = Filename.concat directory "client" in
    if String.equal profile Compatibility.rust.id then begin
      write "client.rs" (Printf.sprintf "include!(%S);\n" source.path ^ {|fn main() {
  let on = |flag: Flag| matches!(flag, Flag::On);
  for first in [false, true] {
      let value = if first { Flag::On } else { Flag::Off };
      assert!(matches!(first_present(None, Some(value)), Some(flag) if on(flag) == first));
      assert!(matches!(first_present(Some(value), None), Some(flag) if on(flag) == first));
      assert!(matches!(flatten(wrap_twice(value)), Some(flag) if on(flag) == first));
      assert!(matches!(flatten(Some(None)), None));
      assert!(matches!(flatten(None), None));
      assert!(on(present(Some(value))));
      assert!(!on(present::<Flag>(None)));
      assert_eq!(on(sample_or(Flag::Off, Reading { sensor: Flag::Off, sample: Some(value) })), first);
      assert_eq!(on(sample_or(value, Reading { sensor: Flag::On, sample: None })), first);
      assert!(matches!(echo(value), Some(flag) if on(flag) == first));
      assert_eq!(on(heard(Some(value))), first);
      assert!(!on(heard(None)));
  }
}
|});
      execute (Native_compiler.rust ()) ["--edition=2024"; Filename.concat directory "client.rs"; "-o"; executable]
    end else begin
      let interface = List.find (fun (artifact : Native.artifact) -> artifact.role = Interface) candidate.artifacts in
      let unit_name = Filename.remove_extension (Filename.basename source.path) in
      let compiler = Native_compiler.ocaml () in
      let cmi = Filename.concat directory (unit_name ^ ".cmi") and cmo = Filename.concat directory (unit_name ^ ".cmo") in
      execute compiler ["-c"; "-o"; cmi; Filename.concat directory interface.path];
      execute compiler ["-I"; directory; "-c"; "-o"; cmo; Filename.concat directory source.path];
      write "client.ml" ("open " ^ String.capitalize_ascii unit_name ^ "\n" ^ {|let () =
  List.iter (fun value ->
  assert (first_present None (Some value) = Some value);
  assert (first_present (Some value) None = Some value);
  assert (flatten (wrap_twice value) = Some value);
  assert (flatten (Some None) = None);
  assert (flatten None = None);
  assert (present (Some value) = On);
  assert (present None = Off);
  assert (sample_or Off { sensor = Off; sample = Some value } = value);
  assert (sample_or value { sensor = On; sample = None } = value);
  assert (echo value = Some value);
  assert (heard (Some value) = value);
  assert (heard None = Off)) [Off; On]
|});
      execute compiler ["-I"; directory; "-o"; executable; cmo; Filename.concat directory "client.ml"]
    end;
    execute executable [])

let () =
  run "presented optional types are native options" (fun () ->
      List.iter (fun profile ->
          let generated = generate profile roots in
          if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.problems));
          let candidate = Option.get generated.candidate in
          let text = String.concat "\n" (List.map (fun (artifact : Native.artifact) -> artifact.contents) candidate.artifacts) in
          let rust = String.equal profile Compatibility.rust.id in
          check "maybe is the native option"
            (if rust then contains text "pub type Maybe<T> = Option<T>;" else contains text "type 'a maybe = 'a option");
          check "nested options keep the native type"
            (if rust then contains text "Option<Option<Flag>>" else contains text "flag maybe maybe");
          check "a record field may be optional"
            (if rust then contains text "pub sample: Option<Flag>," else contains text "sample : flag maybe");
          check "a presented monomorphic type names the native option"
            (if rust then contains text "pub type Reply = Option<Flag>;" else contains text "type reply = flag option");
          check "constructors and patterns are None and Some"
            (if rust then contains text "Some(Some(value))" && contains text "None =>"
             else contains text "Some (Some value)" && contains text "None ->");
          check "no source constructor is generated"
            (if rust then not (contains text "Maybe::Nothing") && not (contains text "Maybe::Just") && not (contains text "Reply::Said")
             else not (contains text " Nothing") && not (contains text "Just (") && not (contains text " Said"));
          native_client profile candidate) [Compatibility.ocaml.id; Compatibility.rust.id]);
  run "an explicit variant layout keeps the source constructors" (fun () ->
      let generated = generate ~layout:{|[targets.test.datatypes.'OptionClient.reply']
form = 'variant'
|} Compatibility.ocaml.id ["echo"] in
      check "variant requested" (Generation.successful generated);
      let text = String.concat "\n" (List.map (fun (artifact : Native.artifact) -> artifact.contents)
          (Option.get generated.candidate).artifacts) in
      check "source constructors kept" (contains text "Said of flag"));
  run "only a selected presentation makes an option" (fun () ->
      let generated = generate ~presentations:[Presentations.option] Compatibility.ocaml.id ["echo"] in
      check "an unselected presentation keeps the source constructors" (Generation.successful generated
          && contains (String.concat "\n" (List.map (fun (artifact : Native.artifact) -> artifact.contents)
              (Option.get generated.candidate).artifacts)) "Said of flag");
      check "an option is not a layout form"
        (Result.is_error (Profile.parse (Source.make ~uri:"memory:///option-layout.toml" ~version:0 {|version = 1
theories = ["OptionClient"]
roots = ["OptionClient.echo"]
[targets.test]
profile = "ocaml-5.5-v1"
[targets.test.datatypes.'OptionClient.reply']
form = 'option'
|}))));
  run "an option alias may not take part in a recursive representation" (fun () ->
      let theory = (Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "OptionCycle" {|theory OptionCycle where
data count = Zero | Next count
def keep : count → count where keep value = value
/// A count presented as an option of itself.
native_mapping count : count where
  option Zero Next
  target rust option
  target ocaml option
|}).theory in
      List.iter (fun profile ->
          let plan = Plan.build ~mappings:(Presentations.mappings ~backend:(backend profile) theory ["OptionCycle.count"])
              ~registry:Backend.defaults ~profile ~contexts:[theory] theory ["OptionCycle.keep"] in
          let target = chosen (Profile.parse (Source.make ~uri:"memory:///option-cycle.toml" ~version:0
              (Printf.sprintf {|version = 1
theories = ["OptionCycle"]
roots = ["OptionCycle.keep"]
[targets.test]
profile = %S
|} profile))) |> fun configuration -> List.hd configuration.targets in
          let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
          check "recursive option alias refused"
            (Option.is_none generated.candidate && List.exists (fun (problem : Problem.t) ->
                 problem.code = Problem.FunctionalRepresentation) generated.problems))
        [Compatibility.ocaml.id; Compatibility.rust.id]);
  run "a generated None or Some would shadow the native option" (fun () ->
      let theory = (Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "OptionShadow" ({|theory OptionShadow where
open import Data.Maybe.Basic
|} ^ Presentations.imports ^ {|data answer = None | Some
fun known : maybe answer → answer where
  known Nothing = None |
  known (Just value) = value
|})).theory in
      let plan = Plan.build ~mappings:(Presentations.mappings ~backend:"ocaml" theory [Presentations.option]) ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts:[theory] theory ["OptionShadow.known"] in
      let target = chosen (Profile.parse (Source.make ~uri:"memory:///option-shadow.toml" ~version:0 {|version = 1
theories = ["OptionShadow"]
roots = ["OptionShadow.known"]
[targets.test]
profile = "ocaml-5.5-v1"
|})) |> fun configuration -> List.hd configuration.targets in
      let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
      check "shadowing constructor refused"
        (Option.is_none generated.candidate && List.exists (fun (problem : Problem.t) ->
             problem.code = Problem.FunctionalName) generated.problems));
  finish ()
