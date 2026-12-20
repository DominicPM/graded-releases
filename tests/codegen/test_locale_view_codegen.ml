(** Interpreted roots retain checked source and distinct fixed values. *)
open Graded
open Graded_codegen
open Check

let source text = Source.make ~uri:"file:///export.toml" ~version:7 text
let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
let contains text part =
  let rec loop index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || loop (index + 1)) in loop 0

let () =
  run "interpreted locale roots retain checked specialisation evidence" (fun () ->
      let base = Numeral_prelude.fresh () in
      let loaded = success (check_document ~uri:"file:///LocaleRoot.grd" ~version:1 base {|theory LocaleRoot where
data bit = Off | On
locale Pick = fixes choice : bit where
  def pick : bit → bit where pick value = choice
end
interpretation AtOn: Pick On by truth
interpretation AtOff: Pick Off by truth
|}) in
      let theory = loaded.theory in
      let selected = Plan.build ~registry:Backend.defaults ~profile:Compatibility.rust.id
          ~contexts:[theory] theory ["LocaleRoot.AtOn.pick"; "LocaleRoot.AtOff.pick"] in
      check "both view roots plan successfully" (Plan.successful selected && List.length selected.roots = 2);
      check "the actual specialisations remain distinct"
        (not (Kernel.term_equal (List.hd selected.roots) (List.nth selected.roots 1)));
      check "reports distinguish the fixed argument values"
        (let first = Graded_wire.Json.member "fixedDigest" (Plan.reference (List.hd selected.roots))
         and second = Graded_wire.Json.member "fixedDigest" (Plan.reference (List.nth selected.roots 1)) in
         first <> Graded_wire.Json.Null && first <> second);
      let views = List.filter_map (fun (symbol : Plan.symbol) ->
          Option.bind symbol.specialisation Source_specialisation.view) selected.symbols in
      check "the source view identities are retained"
        (List.mem "LocaleRoot.AtOn.pick" views && List.mem "LocaleRoot.AtOff.pick" views);
      let client = Theory.import ~name:(Theory_name.of_string "LocaleClient") base [theory] in
      let imported = Plan.build ~registry:Backend.defaults ~profile:Compatibility.rust.id
          ~contexts:[theory] client ["LocaleRoot.AtOn.pick"] in
      check "a public imported interpretation retains its checked source"
        (Plan.successful imported && List.length imported.roots = 1);
      check "root reports distinguish both interpreted views"
        (match Graded_wire.Json.member "roots" (Plan.json selected) with
         | Graded_wire.Json.Array [first; second] ->
             Graded_wire.Json.member "view" first = Graded_wire.Json.String "LocaleRoot.AtOn.pick"
             && Graded_wire.Json.member "view" second = Graded_wire.Json.String "LocaleRoot.AtOff.pick"
         | _ -> false);
      let recovered = Functional_program.build theory (Plan.functional_selection selected) in
      if not (Functional_program.successful recovered) then
        (List.iter (fun problem -> prerr_endline (Problem.text problem)) recovered.problems;
         List.iter (fun (item : Functional_program.item) ->
            List.iter (fun problem -> prerr_endline (Problem.text problem)) item.problems) recovered.items);
      check "the retained specialisations reconstruct source correspondence"
        (Functional_program.successful recovered);
      check "the recovered source evidence revalidates"
        (Result.is_ok (Functional_program.validate_execution recovered));
      let on = List.find (fun (symbol : Plan.symbol) ->
          Option.bind symbol.specialisation Source_specialisation.view = Some "LocaleRoot.AtOn.pick") selected.symbols in
      let off = List.find (fun (symbol : Plan.symbol) ->
          Option.bind symbol.specialisation Source_specialisation.view = Some "LocaleRoot.AtOff.pick") selected.symbols in
      let wrong = Functional_program.symbol ~specialisation:(Option.get on.specialisation) ~context:theory
          ~admission:Admitted ~constructor:false ~equations:off.equations ~problems:[] off.constant in
      let forged = Functional_program.build theory
          (Functional_program.request ~roots:[off.constant] ~symbols:[wrong] ~problems:[]) in
      check "a receipt cannot authorise another view's source"
        (List.exists (fun (item : Functional_program.item) ->
            List.exists (fun problem -> problem.Problem.code = Problem.SpecialisationBinding) item.problems) forged.items);
      let configuration = chosen (Profile.parse (source {|version = 1
theories = ["LocaleRoot"]
roots = ["LocaleRoot.AtOn.pick", "LocaleRoot.AtOff.pick"]
[targets.rs]
profile = "rust-2024-v1"
|})) in
      let target = List.hd configuration.targets in
      let generated = Generation.build ~registry:Backend.defaults ~target theory selected in
      check "the distinct interpreted roots generate Rust candidates" (Generation.successful generated);
      let candidate = Option.get generated.candidate in
      let code = (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents in
      check "the two generated functions preserve their different fixed values"
        (contains code "Bit::Off" && contains code "Bit::On" && contains code "pub fn pick_1");
      Native_client.rust ~client:{|
fn main() {
    assert!(matches!(pick(Bit::On), Bit::Off));
    assert!(matches!(pick_1(Bit::Off), Bit::On));
}|} candidate;
      let configuration = chosen (Profile.parse (source {|version = 1
theories = ["LocaleRoot"]
roots = ["LocaleRoot.AtOn.pick", "LocaleRoot.AtOff.pick"]
[targets.ml]
profile = "ocaml-5.5-v1"
|})) in
      let target = List.hd configuration.targets in
      let selected = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id
          ~contexts:[theory] theory ["LocaleRoot.AtOn.pick"; "LocaleRoot.AtOff.pick"] in
      let generated = Generation.build ~registry:Backend.defaults ~target theory selected in
      check "the distinct interpreted roots generate OCaml candidates" (Generation.successful generated);
      Native_client.ocaml ~client:{|
let () =
  assert (match pick On with Off -> true | On -> false);
  assert (match pick_1 Off with On -> true | Off -> false)|} (Option.get generated.candidate));
  run "a named function parameter retains its source and generates both targets" (fun () ->
      let base = Numeral_prelude.fresh () in
      let loaded = success (check_document ~uri:"file:///LocaleCallback.grd" ~version:1 base {|theory LocaleCallback where
data bit = Off | On
fun flip : bit → bit where flip Off = On | flip On = Off
locale Apply = fixes operation : bit → bit where
  def apply : bit → bit where apply value = operation value
end
interpretation WithFlip: Apply flip by truth
|}) in
      let theory = loaded.theory in
      let roots = ["LocaleCallback.WithFlip.apply"] in
      let targets = [(Compatibility.rust.id, "rs", {|[targets.rs]
profile = "rust-2024-v1"|}); (Compatibility.ocaml.id, "ml", {|[targets.ml]
profile = "ocaml-5.5-v1"|})] in
      List.iter (fun (profile, _, declaration) ->
          let selected = Plan.build ~registry:Backend.defaults ~profile ~contexts:[theory] theory roots in
          check "named callback is admitted with a source receipt" (Plan.successful selected);
          let receipt = List.find_map (fun (symbol : Plan.symbol) -> symbol.specialisation) selected.symbols |> Option.get in
          check "one callback source choice is retained" (List.length (Source_specialisation.callbacks receipt) = 1);
          let config = chosen (Profile.parse (source ("version = 1\ntheories = [\"LocaleCallback\"]\nroots = [\"LocaleCallback.WithFlip.apply\"]\n" ^ declaration ^ "\n"))) in
          let generated = Generation.build ~registry:Backend.defaults ~target:(List.hd config.targets) theory selected in
          check "named callback source generates" (Generation.successful generated);
          let candidate = Option.get generated.candidate in
          if profile = Compatibility.rust.id then
            Native_client.rust ~client:"fn main() { assert!(matches!(apply_flip(Bit::Off), Bit::On)); }" candidate
          else Native_client.ocaml ~client:"let () = assert (match apply_flip Off with On -> true | Off -> false)" candidate)
        targets);
  run "interpreted helpers retain their dependency views" (fun () ->
      let base = Numeral_prelude.fresh () in
      let loaded = success (check_document ~uri:"file:///LocaleDependency.grd" ~version:1 base {|theory LocaleDependency where
data bit = Off | On
locale Pick = fixes choice : bit where
  fun helper : bit → bit where helper Off = choice | helper On = Off
  def outer : bit → bit where outer value = helper value
end
interpretation AtOn: Pick On by truth
|}) in
      let theory = loaded.theory in
      let root = "LocaleDependency.AtOn.outer" in
      let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.rust.id
          ~contexts:[theory] theory [root] in
      check "interpreted dependency is retained with its exact view"
        (List.exists (fun (symbol : Plan.symbol) ->
            Option.bind symbol.specialisation Source_specialisation.view = Some "LocaleDependency.AtOn.helper")
           plan.symbols);
      let program = Functional_program.build theory (Plan.functional_selection plan) in
      check "interpreted dependency reconstructs and validates execution"
        (Functional_program.successful program && Result.is_ok (Functional_program.validate_execution program));
      let helper = List.find (fun (symbol : Plan.symbol) ->
          Option.bind symbol.specialisation Source_specialisation.view = Some "LocaleDependency.AtOn.helper") plan.symbols in
      let receipt = Option.get helper.specialisation in
      let selected_source = Source_specialisation.source receipt in
      let ghost = Kernel.make_variable ("unused", Kernel.make_type_variable "Empty") in
      let equations = List.map (Logic.generalise ghost) selected_source.equations in
      let bad = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:selected_source.constant
          ~equations ~origin:selected_source.origin) in
      let implementations = chosen (Equation_bundle.select
          [chosen (Equation_bundle.make ~name:"unused-locale-pattern-binder" [bad])]) in
      let bad_catalog = Source_specialisation.create ~implementations ~contexts:[theory] theory in
      check "interpreted patterns reject potentially empty unused binders"
        (Result.is_error (Source_specialisation.specialise_view bad_catalog "LocaleDependency.AtOn.helper"));
      let rec branches theorem =
        let proposition = Kernel.conclusion theorem in
        if Syntax.is_forall proposition then
          let variables, theorem = Logic.specialise_all_variables [] theorem in
          List.map (Logic.generalise_list variables) (branches theorem)
        else if Syntax.is_conjunction proposition then
          branches (Logic.left_conjunct theorem) @ branches (Logic.right_conjunct theorem)
        else [theorem] in
      let branches = List.concat_map branches selected_source.equations in
      let variables, equation = Logic.specialise_all_variables [] (List.hd branches) in
      let left, right = Syntax.destruct_equation (Kernel.conclusion equation) in
      let ignored = Kernel.variant (Kernel.conclusion equation :: variables)
          (Kernel.make_variable ("unused", Kernel.type_of left)) in
      let trap = Kernel.make_application (Kernel.make_abstraction (ignored, right), left) in
      let dangerous = Kernel.transitivity equation (Conversion.sym (Conversion.beta_conversion trap))
          |> Logic.generalise_list variables in
      let bad = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:selected_source.constant
          ~equations:(dangerous :: List.tl branches) ~origin:selected_source.origin) in
      let implementations = chosen (Equation_bundle.select
          [chosen (Equation_bundle.make ~name:"strict-locale-pattern" [bad])]) in
      let bad_catalog = Source_specialisation.create ~implementations ~contexts:[theory] theory in
      check "interpreted patterns reject recursive self-use in a beta redex"
        (Result.is_error (Source_specialisation.specialise_view bad_catalog "LocaleDependency.AtOn.helper"));
      let outer = List.find (fun (definition : Functional_program.definition) ->
          Option.bind definition.symbol.specialisation Source_specialisation.view = Some root) program.order in
      check "the IR calls the planned interpreted helper"
        (List.exists (Kernel.term_equal helper.constant) outer.code.globals);
      let target = chosen (Profile.parse (source {|version = 1
theories = ["LocaleDependency"]
roots = ["LocaleDependency.AtOn.outer"]
[targets.native]
profile = "rust-2024-v1"
|})) |> fun profile -> List.hd profile.targets in
      let result = Generation.build ~registry:Backend.defaults ~target theory plan in
      if not (Generation.successful result) then failwith (String.concat "\n" (List.map Problem.text result.problems));
      Native_client.rust ~external_client:true
        ~client:"fn main() { assert!(matches!(outer(Bit::Off), Bit::On)); assert!(matches!(outer(Bit::On), Bit::Off)); }"
        (Option.get result.candidate);
      let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id
          ~contexts:[theory] theory [root] in
      let target = chosen (Profile.parse (source {|version = 1
theories = ["LocaleDependency"]
roots = ["LocaleDependency.AtOn.outer"]
[targets.native]
profile = "ocaml-5.5-v1"
|})) |> fun profile -> List.hd profile.targets in
      let result = Generation.build ~registry:Backend.defaults ~target theory plan in
      if not (Generation.successful result) then failwith (String.concat "\n" (List.map Problem.text result.problems));
      Native_client.ocaml ~client:"let () = assert (match outer Off, outer On with On, Off -> true | _ -> false)"
        (Option.get result.candidate));
  run "ambiguous interpreted dependencies do not pick a provenance" (fun () ->
      let base = Numeral_prelude.fresh () in
      let loaded = success (check_document ~uri:"file:///AmbiguousLocale.grd" ~version:1 base {|theory AmbiguousLocale where
data bit = Off | On
locale Pick = fixes choice : bit where
  def helper : bit → bit where helper value = choice
  def outer : bit → bit where outer value = helper value
end
interpretation AtOn: Pick On by truth
interpretation AlsoOn: Pick On by truth
|}) in
      let theory = loaded.theory in
      let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.rust.id
          ~contexts:[theory] theory ["AmbiguousLocale.AtOn.outer"] in
      check "neither duplicate helper view is chosen"
        (not (List.exists (fun (symbol : Plan.symbol) ->
            match Option.bind symbol.specialisation Source_specialisation.view with
            | Some name -> name = "AmbiguousLocale.AtOn.helper" || name = "AmbiguousLocale.AlsoOn.helper"
            | None -> false) plan.symbols)));
  run "ID4 interpreted update reaches planning" (fun () ->
      let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "ID4ExportProbe" {|theory ID4ExportProbe where
open import Data.Boolean.Basic
open import Data.Boolean.Equality
open import Data.Maybe.Basic
open import MachineLearning.DecisionTree.ID4.Update

def observed : bool → bool → bool where observed sample attribute = sample
def label : bool → bool where label sample = sample
def advance : bool → bool → bool where advance state sample = sample
def positive : bool → bool where positive state = state
def negative : bool → bool where negative state = state
def best : bool → maybe bool where best state = Just True
def still_best : bool → bool → bool where still_best state attribute = attribute
interpretation BooleanID4: ID4Update observed label False advance positive negative best still_best by truth
|} in
      let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.rust.id
          ~contexts theory ["ID4ExportProbe.BooleanID4.update"] in
      check "the interpreted update reaches the source planner" (List.length plan.roots = 1);
      let root = List.find (fun (symbol : Plan.symbol) ->
          Option.bind symbol.specialisation Source_specialisation.view =
            Some "ID4ExportProbe.BooleanID4.update") plan.symbols in
      let receipt = Option.get root.specialisation in
      check "the implicit equality instance has a checked dictionary receipt"
        (List.length (Source_specialisation.dictionaries receipt) = 1);
      check "all seven callback source choices are retained"
        (List.length (Source_specialisation.callbacks receipt) = 7);
      let catalog = Source_specialisation.create ~contexts theory in
      check "the actual ID4 source specialisation revalidates"
        (Source_specialisation.validate catalog receipt = Ok ());
      List.iter (fun name ->
          let view = "ID4ExportProbe.BooleanID4." ^ name in
          let receipt = chosen (Source_specialisation.specialise_view catalog view) in
          check ("the ID4 helper view revalidates: " ^ name)
            (Source_specialisation.validate catalog receipt = Ok ()))
        ["leaf_after"; "node_after"; "leaf_pair"; "node_pair"; "reset_tree"];
      let signature = Theory.signature theory in
      let name = "Data.Tree.Branching.fold" in
      let constant = Kernel.make_constant_at_type signature (name, Kernel.constant_type signature name) in
      let branching = List.find (fun context ->
          Theory_name.to_string (Theory.name context) = "Data.Tree.Branching") contexts in
      let cases = List.hd (Theory.fact branching (Ident.of_string "Data.Tree.Branching.tree.cases")).theorems in
      let cases = if Syntax.is_forall (Kernel.conclusion cases) then cases else
          Logic.generalise_list (Kernel.free_variables (Kernel.conclusion cases)) cases in
      let value, _ = Syntax.destruct_forall (Kernel.conclusion cases) in
      let source_type = Kernel.type_of value in
      let constructor name = Kernel.make_constant_at_type signature
          (name, Kernel.constant_type signature name) in
      let constructors = List.map constructor ["Data.Tree.Branching.Leaf"; "Data.Tree.Branching.Node"] in
      let view = chosen (Source_constructor_coverage.make theory ~source_type ~constructors ~exhaustion:cases) in
      check "branching constructors have checked exact coverage"
        (Result.is_ok (Source_constructor_coverage.validate theory view));
      check "missing constructors cannot reuse exhaustion evidence"
        (Result.is_error (Source_constructor_coverage.make theory ~source_type
           ~constructors:[List.hd constructors] ~exhaustion:cases));
      check "duplicate constructors cannot reuse exhaustion evidence"
        (Result.is_error (Source_constructor_coverage.make theory ~source_type
           ~constructors:[List.hd constructors; List.hd constructors] ~exhaustion:cases));
      check "foreign signatures cannot validate the view"
        (Result.is_error (Source_constructor_coverage.validate (Foundation.create (Bootstrap.create ())) view));
      let classical_cases = Kernel.lift (World.classical) cases in
      check "stronger-world evidence cannot enter an intuitionistic view"
        (Result.is_error (Source_constructor_coverage.make theory ~source_type ~constructors ~exhaustion:classical_cases));
      let classical_view = chosen (Source_constructor_coverage.make ~world:World.classical theory
          ~source_type ~constructors ~exhaustion:classical_cases) in
      check "view revalidation enforces its evidence world"
        (Result.is_error (Source_constructor_coverage.validate theory classical_view) &&
         Result.is_ok (Source_constructor_coverage.validate ~world:World.classical theory classical_view));
      let equations = List.concat_map Logic.conjuncts
          (Theory.fact branching (Ident.of_string "Data.Tree.Branching.fold.simps")).theorems in
      let entry = chosen (Equation_bundle.entry signature ~constant ~equations
          ~origin:{label = "branching fold equations"; source = None}) in
      let implementations = chosen (Equation_bundle.select
          [chosen (Equation_bundle.make ~name:"branching-fold" [entry])]) in
      List.iter (fun profile ->
          let plan = Plan.build ~implementations ~registry:Backend.defaults ~profile ~contexts theory
              ["ID4ExportProbe.BooleanID4.update"] in
          check "the checked fold equations are retained as a selected presentation" (Plan.successful plan);
          let program = Functional_program.build theory (Plan.functional_selection plan) in
          check "the tree's own constructors are admitted as patterns of the fold equations"
            (not (List.exists (fun problem -> problem.Problem.code = Problem.EquationPattern) program.problems)))
        [Compatibility.ocaml.id; Compatibility.rust.id]);
  finish ()
