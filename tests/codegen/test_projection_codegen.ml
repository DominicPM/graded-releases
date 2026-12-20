(** Default selector recovery must preserve checked selection and native values. *)
open Graded
open Graded_codegen
open Check
module J = Graded_wire.Json
let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
let theory = (Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "ProjectionClient" ("theory ProjectionClient where\n" ^ Presentations.imports ^ {|open import Function.Basic
data flag = Off | On
/// Two independently readable fields.
structure status = first_flag : flag, second_flag : flag
def swap : status → status where swap value = mk_status (second_flag value) (first_flag value)
/// A local in one branch has the same name as the field read after it.
def swap_when : flag → status → status where
  swap_when condition value =
    (case condition of
       Off ⇒ value
     | On ⇒ (let first_flag = second_flag value in
             mk_status first_flag (ProjectionClient.first_flag value)))
/// Field names that are target keywords keep the positional layout.
structure keywords = method : flag, impl : flag
def keep_keywords : keywords → keywords where keep_keywords value = value
/// A positional single-constructor datatype stays a variant.
data wrapped = Wrap flag
def keep_wrapped : wrapped → wrapped where keep_wrapped value = value
def first_product : Prelude.Product.product flag flag → flag where first_product value = Prelude.Product.fst value
def second_product : Prelude.Product.product flag flag → flag where second_product value = Prelude.Product.snd value
fun invert : flag → flag where invert Off = On | invert On = Off
def named_alias : flag → flag where named_alias = invert
class reversible α where
  invert_value : α → α
instance reversible flag where
  def invert_value : flag → flag where invert_value value = invert value
by truth
def class_alias : flag → flag where class_alias = invert_value
def callback_use : (flag → flag) → flag → flag where callback_use operation value = operation value
def callback_alias : (flag → flag) → flag → flag where callback_alias = callback_use
def returns_invert : flag → flag → flag where returns_invert ignored = invert
def applied_alias : flag → flag where applied_alias = returns_invert Off
def ignore_flag : flag → flag → flag where ignore_flag ignored value = value
def applied_identity : flag → flag where applied_identity = ignore_flag Off
def lambda_alias : flag → flag where lambda_alias = (λvalue. invert value)
|})).theory
let source name = Kernel.make_constant (Theory.signature theory) ("ProjectionClient." ^ name, [])
let original_equations constant =
  match constant with
  | Kernel.Constant (identity, _) ->
      let entry = Option.get (Code_registry.find (Theory.environment theory).code identity) in
      [entry.equations]
  | _ -> assert false
let roots = ["swap"; "swap_when"; "first_product"; "second_product"; "named_alias"; "class_alias"; "applied_identity";
  "keep_keywords"; "keep_wrapped"]
(* Pairs are presented as each target's own tuple. *)
let plan ?(implementations = Equation_bundle.empty) profile names =
  let mappings = Presentations.mappings ~backend:(if profile = Compatibility.rust.id then "rust" else "ocaml")
      theory [Presentations.tuple] in
  Plan.build ~mappings ~implementations ~registry:Backend.defaults ~profile ~contexts:[theory] theory
    (List.map (fun name -> "ProjectionClient." ^ name) names)
let target profile =
  chosen (Profile.parse (Source.make ~uri:"memory:///projection-client.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["ProjectionClient"]
roots = ["ProjectionClient.swap"]
[targets.test]
profile = %S
|} profile))) |> fun configuration -> List.hd configuration.targets
let generate profile =
  let plan = plan profile roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let generated = Generation.build ~registry:Backend.defaults ~target:(target profile) theory plan in
  if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.problems));
  plan, generated, Option.get generated.candidate
let contains text part =
  let rec find index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || find (index + 1)) in find 0
let native_client profile candidate =
  let directory = Filename.temp_file "graded-projection-client-" "" in
  Sys.remove directory; Unix.mkdir directory 0o700;
  let write name text = Out_channel.with_open_bin (Filename.concat directory name) (fun output -> output_string output text) in
  let execute program arguments =
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.)
        ~description:"native product and record projection client" ~program ~arguments () in
    if result.status <> Unix.WEXITED 0 then failwith (program ^ ": " ^ result.output) in
  Fun.protect ~finally:(fun () -> Array.iter (fun name -> Sys.remove (Filename.concat directory name))
      (Sys.readdir directory); Unix.rmdir directory) (fun () ->
    List.iter (fun (artifact : Native.artifact) -> write artifact.path artifact.contents) candidate.Native.artifacts;
    let source = List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts in
    let executable = Filename.concat directory "client" in
    if String.equal profile Compatibility.rust.id then begin
      write "client.rs" (Printf.sprintf "include!(%S);\n" source.path ^ {|fn main() {
  for first in [false, true] { for second in [false, true] {
      let flag = |value| if value { Flag::On } else { Flag::Off };
      let Status { first_flag, second_flag } = swap(Status { first_flag: flag(first), second_flag: flag(second) });
      assert_eq!(matches!(first_flag, Flag::On), second);
      assert_eq!(matches!(second_flag, Flag::On), first);
      let swapped = swap_when(Flag::On, Status { first_flag: flag(first), second_flag: flag(second) });
      assert_eq!(matches!(swapped.first_flag, Flag::On), second);
      assert_eq!(matches!(swapped.second_flag, Flag::On), first);
      assert_eq!(matches!(first_product((flag(first), flag(second))), Flag::On), first);
      assert_eq!(matches!(second_product((flag(first), flag(second))), Flag::On), second);
      assert_eq!(matches!(named_alias(flag(first)), Flag::On), !first);
      assert_eq!(matches!(class_alias(flag(first)), Flag::On), !first);
      assert_eq!(matches!(applied_identity(flag(first)), Flag::On), first);
  }}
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
  List.iter (fun first -> List.iter (fun second ->
  let flag value = if value then On else Off in
  let { first_flag; second_flag } = swap { first_flag = flag first; second_flag = flag second } in
  assert ((first_flag = On) = second); assert ((second_flag = On) = first);
  assert ((first_product (flag first, flag second) = On) = first);
  assert ((second_product (flag first, flag second) = On) = second);
  assert ((named_alias (flag first) = On) = not first);
  assert ((class_alias (flag first) = On) = not first);
  assert ((applied_identity (flag first) = On) = first)
  ) [false; true]) [false; true]
|});
      execute compiler ["-I"; directory; "-o"; executable; cmo; Filename.concat directory "client.ml"]
    end;
    execute executable [])

let () =
  run "default selector recovery removes representation dependencies and reports evidence" (fun () ->
      List.iter (fun profile ->
          let plan, generated, candidate = generate profile in
          let recovered = List.filter (fun (node : Plan.symbol) -> match node.normalisation with
              | Some receipt -> Option.is_none (Source_normalisation.original receipt) | None -> false) plan.symbols in
          (* Each product selector at the flags also plans its generic
             definition, the shared item that runs it. *)
          check "two record and two product selectors recovered, with the product selectors' generic definitions"
            (List.length recovered = 6);
          check "default recovery is separate from explicit bundles" (List.for_all (fun (node : Plan.symbol) -> Option.is_none node.implementation) recovered);
          check "abstract record representation is unreachable" (not (List.exists (fun (node : Plan.symbol) ->
              contains (J.encode (Plan.reference node.constant)) "rep_status") plan.symbols));
          check "trace records original checked facts" (contains (J.encode (Plan.json plan)) "constructor-projection");
          let alias = List.find (fun (node : Plan.symbol) -> Kernel.term_equal node.constant (source "class_alias")) plan.symbols in
          let receipt = Option.get alias.normalisation in
          check "composed dispatch and eta retains canonical evidence"
            (Source_normalisation.instance_evidence receipt <> []
             && J.member "kind" (Source_normalisation.json receipt) = J.String "instance-dispatch-alias-eta");
          let original = Option.get (Source_normalisation.original receipt) in
          check "composed receipt retains the original class-method selection"
            (List.for_all2 (fun first second -> Syntax.compare_thm first second = 0)
                original.equations (original_equations alias.constant));
          check "actual selected functional program revalidates" (Result.is_ok
              (Functional_program.validate_execution (Option.get generated.functional)));
          let application = List.find (fun (node : Plan.symbol) -> Kernel.term_equal node.constant (source "applied_identity")) plan.symbols in
          let application = Option.get application.normalisation in
          check "closed application eta retains its actual original equation"
            (J.member "kind" (Source_normalisation.json application) = J.String "named-function-alias-eta"
             && List.for_all2 (fun first second -> Syntax.compare_thm first second = 0)
                  (Option.get (Source_normalisation.original application)).equations
                  (original_equations (source "applied_identity")));
          let text = String.concat "\n" (List.map (fun (artifact : Native.artifact) -> artifact.contents) candidate.artifacts) in
          let rust = String.equal profile Compatibility.rust.id in
          check "a structure with checked selectors is a native record named by its fields"
            (if rust then contains text "pub struct Status {" && contains text "pub first_flag: Flag,"
             else contains text "type status = {" && contains text "first_flag : flag");
          check "the theory's product is a native tuple"
            (if rust then contains text "(Flag, Flag)" else contains text "flag * flag");
          check "target keywords as field names keep the positional layout"
            (if rust then contains text "enum Keywords" else contains text "Mk_keywords of");
          check "a positional datatype is not presented as a record"
            (if rust then contains text "enum Wrapped" else contains text "Wrap of");
          native_client profile candidate) [Compatibility.ocaml.id; Compatibility.rust.id]);
  run "composed dispatch eta preserves explicit equation choices" (fun () ->
      List.iter (fun name ->
          let constant = source name in
          let origin = {Equation_bundle.label = "explicit unsaturated alias"; source = None} in
          let entry = chosen (Equation_bundle.entry (Theory.signature theory) ~constant
              ~equations:(original_equations constant) ~origin) in
          let bundle = chosen (Equation_bundle.make ~name:"unsaturated-choice" [entry]) in
          let plan = plan ~implementations:(chosen (Equation_bundle.select [bundle])) Compatibility.rust.id [name] in
          if not (Plan.successful plan) then failwith (Plan.text plan);
          let node = List.find (fun (node : Plan.symbol) -> Kernel.term_equal node.constant constant) plan.symbols in
          check "explicit alias choice retained" (Option.is_some node.implementation);
          check "only dispatch applies to an explicit class alias" (match node.normalisation with
              | None -> String.equal name "named_alias" || String.equal name "applied_identity"
              | Some receipt -> String.equal name "class_alias"
                  && J.member "kind" (Source_normalisation.json receipt) = J.String "instance-dispatch");
          let generated = Generation.build ~registry:Backend.defaults ~target:(target Compatibility.rust.id) theory plan in
          if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.problems));
          let candidate = Option.get generated.candidate in
          let text = String.concat "\n" (List.map (fun (artifact : Native.artifact) -> artifact.contents) candidate.artifacts) in
          check "an explicit unsaturated alias returns its native callable without eta expansion"
            (contains text (Printf.sprintf "pub fn %s() -> impl Fn(Flag) -> Flag {" name));
          let inverts = not (String.equal name "applied_identity") in
          Native_client.rust ~client:(Printf.sprintf {|fn main() {
    let alias = %s();
    assert!(matches!(alias(Flag::Off), Flag::%s));
    assert!(matches!(alias(Flag::On), Flag::%s));
}|} name (if inverts then "On" else "Off") (if inverts then "Off" else "On")) candidate)
        ["named_alias"; "class_alias"; "applied_identity"]);
  run "closed alias eta preserves callback and returned helper boundaries" (fun () ->
      List.iter (fun name ->
          let plan = plan Compatibility.rust.id [name] in
          if not (Plan.successful plan) then failwith (Plan.text plan);
          let node = List.find (fun (node : Plan.symbol) -> Kernel.term_equal node.constant (source name)) plan.symbols in
          check "only the closed first-order application receives eta"
            (Option.is_some node.normalisation = String.equal name "applied_alias");
          let generated = Generation.build ~registry:Backend.defaults ~target:(target Compatibility.rust.id) theory plan in
          if String.equal name "callback_alias" then
            check "higher-order missing parameters remain refused"
              (Option.is_none generated.candidate && List.exists (fun problem -> problem.Problem.code = Problem.FunctionalHigherOrder) generated.problems)
          else begin
            if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.problems));
            Native_client.rust ~client:{|fn main() {
    assert!(matches!(applied_alias(Flag::Off), Flag::On));
    assert!(matches!(applied_alias(Flag::On), Flag::Off));
}|} (Option.get generated.candidate)
          end)
        ["callback_alias"; "applied_alias"];
      let plan = plan Compatibility.rust.id ["lambda_alias"] in
      let node = List.find (fun (node : Plan.symbol) -> Kernel.term_equal node.constant (source "lambda_alias")) plan.symbols in
      check "source abstractions do not receive alias eta" (Option.is_none node.normalisation));
  run "an explicit source equation bundle prevents default selector substitution" (fun () ->
      let constant = source "first_flag" in
      let equations = original_equations constant in
      let origin = {Equation_bundle.label = "explicit original selector definition"; source = None} in
      let bundle = chosen (Equation_bundle.entry (Theory.signature theory) ~constant ~equations ~origin)
          |> fun entry -> chosen (Equation_bundle.make ~name:"representation-body" [entry]) in
      let plan = plan ~implementations:(chosen (Equation_bundle.select [bundle])) Compatibility.ocaml.id ["first_flag"] in
      let selector = List.find (fun (node : Plan.symbol) -> Kernel.term_equal constant node.constant) plan.symbols in
      check "explicit choice kept" (Option.is_some selector.implementation && Option.is_none selector.normalisation);
      check "its actual dependency, the eliminator it is defined by, is kept" (List.exists (fun dependency ->
          contains (J.encode (Plan.reference dependency)) "status.case") selector.dependencies));
  run "untrusted requests cannot rebind a projection receipt to other selected equations" (fun () ->
      let plan = plan Compatibility.ocaml.id ["first_flag"] in
      let nodes = List.map (fun (node : Plan.symbol) ->
          let equations = if Kernel.term_equal node.constant (source "first_flag") then
              original_equations node.constant else node.equations in
          Functional_program.symbol ?normalisation:node.normalisation ?context:node.context ~admission:Admitted
            ~constructor:node.constructor ~equations ~problems:[] node.constant) plan.symbols in
      let program = Functional_program.build theory (Functional_program.request ~roots:plan.roots ~symbols:nodes ~problems:[]) in
      check "binding mismatch is precise" (List.exists (fun problem -> problem.Problem.code = Problem.NormalisationBinding) program.problems));
  run "explicit lowercase constructor overrides are refused as written" (fun () ->
      let plan = plan Compatibility.ocaml.id ["swap"] in
      let configuration = chosen (Profile.parse (Source.make ~uri:"memory:///bad-projection-name.toml" ~version:0 {|version = 1
theories = ["ProjectionClient"]
roots = ["ProjectionClient.swap"]
[targets.test]
profile = "ocaml-5.5-v1"
[targets.test.datatypes."ProjectionClient.status"]
constructors = [["ProjectionClient.mk_status", "lowercase"]]
|})) in
      let generated = Generation.build ~registry:Backend.defaults
          ~target:(List.hd configuration.targets) theory plan in
      check "override is not silently capitalised" (Option.is_none generated.candidate && List.exists (fun problem ->
          problem.Problem.code = Problem.FunctionalName && contains problem.message "lowercase") generated.problems));
  run "retained private declaring contexts supply checked selector evidence" (fun () ->
      let files = ["ProjectionProvider", {|theory ProjectionProvider where
data flag = Off | On
structure status = first_flag : flag, second_flag : flag
|}; "ProjectionWrapper", {|theory ProjectionWrapper where
import ProjectionProvider
def read : ProjectionProvider.status → ProjectionProvider.flag where read value = ProjectionProvider.first_flag value
|}; "ProjectionOverlay", {|theory ProjectionOverlay where import ProjectionWrapper
|}] in
      let workspace = Graded_editor.Workspace.create "../src/mathematics" in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some text -> Ok (Source.make ~uri:("memory:///" ^ Theory_name.to_string name ^ ".grd") ~version:0 text)
        | None -> Graded_editor.Workspace.read workspace name in
      let entry = match Theory_loader.load (Theory_loader.create (Foundation.create (Bootstrap.create ())))
          ~read (Theory_name.of_string "ProjectionOverlay") with
        | Ok (_, entry) -> entry | Error diagnostic -> failwith (Diagnostic.to_string diagnostic) in
      check "selector facts are not public in overlay" (Option.is_none
          (Theory.find_fact entry.theory (Ident.of_string "ProjectionProvider.status.simps")));
      let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id
          ~contexts:(List.map snd entry.dependencies) entry.theory ["ProjectionWrapper.read"] in
      if not (Plan.successful plan) then failwith (Plan.text plan);
      let program = Functional_program.build entry.theory (Plan.functional_selection plan) in
      check "retained private proof context succeeds" (Functional_program.successful program);
      check "private normalisation receipt revalidates" (Result.is_ok (Functional_program.validate_execution program)));
  finish ()
