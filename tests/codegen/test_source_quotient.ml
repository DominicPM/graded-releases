(** Quotient source inventories retain checked declarations across imports,
    without treating an equivalence class as an executable representation. *)
open Graded
open Graded_codegen
open Kernel
open Check

let foundation = Foundation.create (Bootstrap.create ())
let loaded = Library_fixture.load_text foundation "QuotientProbe" {|theory QuotientProbe where
open import Data.Boolean.Basic
open import Data.List.Basic
open import Data.Product.Basic
import Language.Extraction.Mappings.Boolean
quotient bits = bool / (λx y. x = y) via classify by auto
specification flip : bits → bits where flip (classify value) = classify (notb value)
by (quotient; auto)
def invert : bits → bits where invert value = flip value
def flip_alias : bits → bits where flip_alias = flip
def invert_alias : bits → bits where invert_alias value = flip_alias value
def use_notb : bool → bool where use_notb value = notb value
def representative_truth : bool → bool where representative_truth value = value
specification observe_bit : bits → bool where
  observe_bit (classify value) = representative_truth value
by (quotient; auto)
def use_observe : bits → bool where use_observe value = observe_bit value
def embed_bit : bool → bits where embed_bit value = classify (notb value)
lemma embed_bit_representative:
  shows embed_bit value = classify (notb value)
by (simp add: embed_bit.def)
def choose_first : bool → bool → bool where choose_first first second = first
specification mixed : bits → bool → bits where
  mixed (classify value) flag = classify (choose_first value flag)
by (quotient; auto)
lemma repeated_mixed: shows mixed (classify value) value = classify (choose_first value value)
by (simp only: mixed.spec)
def use_embed : bool → bits where use_embed value = embed_bit value
def use_mixed : bits → bool → bits where use_mixed value flag = mixed value flag
def keep : bits → bits where keep value = value
def keep_list : list bits → list bits where keep_list values = values
fun first_bit : bits × bits → bits where first_bit (first, second) = first
def through_pair : bits → bits where through_pair value = first_bit (value, value)
def same : bits → bits → prop where same first second = (first = second)
def second_bit : bits → bits → bits where second_bit first second = second
def apply_bits : (bits → bits) → bits → bits where apply_bits f value = f value
def replace_bit : bits → bits → bits where replace_bit value other = apply_bits (second_bit value) other
|}
let theory = loaded.theory
let parse theory text = Parser.parse_type (Theory.syntax theory) ~scope:(Theory.scope theory) text
let contains text part =
  let rec find index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || find (index + 1)) in
  find 0

let () =
  run "quotient evidence is visible and retains its declaration" (fun () ->
      let ty = parse theory "bits" in
      let receipt = Option.get (Source_quotient.find theory ty) in
      check "exact instantiated type" (type_equal receipt.ty ty);
      check "projection has the actual quotient result"
        (type_equal (snd (Syntax.destruct_function_type (type_of receipt.projection))) ty);
      check "all original source laws are closed, admitted and constructive"
        (Result.is_ok (Source_quotient.validate theory receipt));
      check "unrelated datatypes are not quotients"
        (Source_quotient.find theory (parse theory "bool") = None);
      let joined = Theory.import ~name:(Theory_name.of_string "QuotientImport") theory [] in
      check "a downstream context retains the same quotient evidence"
        (Result.is_ok (Source_quotient.validate joined receipt)));
  run "independent signatures cannot reuse quotient evidence" (fun () ->
      let foreign = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "QuotientProbe" {|theory QuotientProbe where
open import Data.Boolean.Basic
quotient bits = bool / (λx y. x = y) via classify by auto
|} in
      let receipt = Option.get (Source_quotient.find theory (parse theory "bits")) in
      check "equal printed names in a foreign signature are refused"
        (Result.is_error (Source_quotient.validate foreign.theory receipt)));
  run "a constant of a quotient is an operation without inputs" (fun () ->
      let loaded = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "QuotientConstant" {|theory QuotientConstant where
open import Data.Boolean.Basic
quotient bits = bool / (λx y. x = y) via classify by auto
def low_code : bool where low_code = False
def low : bits where low = classify False
lemma low_representative: shows low = classify low_code by (simp add: low.def low_code.def)
|} in
      let theory = loaded.theory in
      let receipt = Option.get (Source_quotient.find theory (parse theory "bits")) in
      let operation = make_constant (Theory.signature theory) ("QuotientConstant.low", []) in
      let law name = List.hd (Theory.fact theory (Ident.of_string name)).theorems in
      let lifted = match Source_quotient_operation.create theory ~quotient:receipt ~operation
                           ~law:(law "QuotientConstant.low_representative") with
        | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
      check "the constant has no inputs, a projected result and its named helper"
        (List.is_empty (Source_quotient_operation.inputs lifted) && Source_quotient_operation.projected_result lifted
         && Option.is_some (Source_quotient_operation.helper lifted)
         && Result.is_ok (Source_quotient_operation.validate theory lifted)));
  run "quotient source evidence does not hide logical support" (fun () ->
      (* The specification genuinely uses excluded middle: a cut whose
         hypothesis the proof never needs charges nothing. *)
      let loaded = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "QuotientSupport" {|theory QuotientSupport where
open import Data.Boolean.Basic
lemma (at grade C) excluded: shows ∀p : prop. p ∨ ¬p by blast
specification c : prop where c = (∀p : prop. p ∨ ¬p) grade C
  using excluded by (unique; (witness (⊤) | intro); simp)
quotient (at grade C) loose = bool / (λx y. x = y ∨ c) via classify by auto
|} in
      let receipt = Option.get (Source_quotient.find loaded.theory (parse loaded.theory "loose")) in
      check "classical support is refused at the constructive world"
        (Result.is_error (Source_quotient.validate loaded.theory receipt)));
  run "library rational quotient keeps its source package" (fun () ->
      let rational = Library_fixture.load (Foundation.create (Bootstrap.create ())) "Arithmetic.Rational.Basic" in
      let ty = parse rational "Arithmetic.Rational.Basic.rat" in
      let receipt = Option.get (Source_quotient.find rational ty) in
      check "rational projection is the declared fraction constructor"
        (match receipt.projection with Constant (symbol, _) -> symbol.name = "Arithmetic.Rational.Basic.fraction" | _ -> false);
      check "the checked rational laws are admitted"
        (Result.is_ok (Source_quotient.validate rational receipt));
      let addition = match (Theory.fact rational (Ident.of_string "Arithmetic.Rational.Basic.fraction_add")).theorems with
        | [value] -> value | _ -> failwith "expected the single fraction addition theorem" in
      let variables, specialised = Logic.specialise_all_variables [] addition in
      let head, arguments = Syntax.strip_applications (Syntax.left_side (conclusion specialised)) in
      let prefix = List.filteri (fun index _ -> index < List.length arguments - List.length variables) arguments in
      let operation = Syntax.make_applications (head, prefix) in
      let lifted = match Source_quotient_operation.create rational ~quotient:receipt ~operation ~law:addition with
        | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
      check "actual fraction-addition equation has two representative inputs"
        (List.length (Source_quotient_operation.inputs lifted) = 2);
      check "representative equation revalidates"
        (Result.is_ok (Source_quotient_operation.validate rational lifted));
      check "an expanded rational representative body cannot bypass a named executable helper"
        (Source_quotient_operation.helper lifted = None);
      check "a different source operation is refused"
        (Result.is_error (Source_quotient_operation.create rational ~quotient:receipt ~operation:receipt.projection ~law:addition));
      check "an assumed equation cannot be used as a checked operation law"
        (Result.is_error (Source_quotient_operation.create rational ~quotient:receipt ~operation
             ~law:(assume (conclusion addition))));
      let multiplication = match (Theory.fact rational (Ident.of_string "Arithmetic.Rational.Basic.fraction_multiply")).theorems with
        | [value] -> value | _ -> failwith "expected the single fraction multiplication theorem" in
      let variables, specialised = Logic.specialise_all_variables [] multiplication in
      let head, arguments = Syntax.strip_applications (Syntax.left_side (conclusion specialised)) in
      let prefix = List.filteri (fun index _ -> index < List.length arguments - List.length variables) arguments in
      let product = Syntax.make_applications (head, prefix) in
      let lifted_product = match Source_quotient_operation.create rational ~quotient:receipt ~operation:product ~law:multiplication with
        | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
      check "rational multiplication has separate checked correspondence"
        (not (term_equal product operation) && Result.is_ok (Source_quotient_operation.validate rational lifted_product));
      let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts:[] rational
          ["Arithmetic.Rational.Basic.fraction"] in
      let problems = plan.problems @ List.concat_map (fun (symbol : Plan.symbol) -> symbol.problems) plan.symbols in
      check "without a selected representation, the rational projection is the constructor of its representatives"
        (List.is_empty problems && List.exists (fun (symbol : Plan.symbol) ->
             symbol.constructor && term_equal symbol.constant receipt.projection) plan.symbols));
  run "explicit quotient carrier contracts support identity forwarding" (fun () ->
      let ty = parse theory "bits" in
      let contract : Mapping.contract = {label = "quotient Boolean carrier";
        statement = "Boolean values represent this equality quotient"; source = None} in
      List.iter (fun (backend, profile) ->
          let mapping = match Mapping.external_representation (Theory.signature theory) ~source_type:ty
              ~target:["bool"] ~contract with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let mappings = match Mapping.make ~operations:[] ~representations:[mapping] with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let description = Printf.sprintf {|version = 1
 theories = ["QuotientProbe"]
 roots = ["QuotientProbe.keep"]
 [targets.native]
 profile = "%s"
 |} profile in
          let parsed = match Profile.parse (Source.make ~uri:"memory:///quotient.toml" ~version:0 description) with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let target = List.hd parsed.targets in
          let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts:(List.map snd loaded.dependencies)
              theory ["QuotientProbe.keep"] in
          if not (Plan.successful plan) then failwith (Plan.text plan);
          let refused root code =
            let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts:(List.map snd loaded.dependencies)
                theory [root] in
            let problems = plan.problems @ List.concat_map (fun (symbol : Plan.symbol) -> symbol.problems) plan.symbols in
            not (Plan.successful plan) && List.exists (fun (problem : Problem.t) -> problem.code = code) problems in
          let nested = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts:(List.map snd loaded.dependencies)
              theory ["QuotientProbe.keep_list"] in
          check "nested quotient is admissible for internal representation" (Plan.successful nested);
          let nested_output = Generation.build ~registry:Backend.defaults ~target theory nested in
          check "a codec-free quotient carrier crosses a public composite boundary" (Generation.successful nested_output);
          let private_description = Printf.sprintf {|version = 1
 theories = ["QuotientProbe"]
 roots = ["QuotientProbe.through_pair", "QuotientProbe.keep_list"]
 [targets.native]
 profile = "%s"
 [targets.native.symbols."QuotientProbe.keep_list"]
 visibility = "private"
 [targets.native.symbols."QuotientProbe.first_bit"]
 visibility = "private"
 [targets.native.datatypes."QuotientProbe.bits × QuotientProbe.bits"]
 visibility = "private"
 [targets.native.datatypes."list QuotientProbe.bits"]
 visibility = "private"
 |} profile in
          let private_profile = match Profile.parse (Source.make ~uri:"memory:///private-quotient.toml" ~version:0 private_description) with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let private_target = List.hd private_profile.targets in
          let opposite = if backend = "rust" then ["crate"; "contract"; "convert"] else ["Stdlib"; "not"] in
          let opposite_type = if backend = "rust" then ["crate"; "contract"; "BoolValue"] else ["bool"] in
          let opposite_contract : Mapping.contract = {label = "complemented Boolean quotient";
            statement = "Both conversions negate Boolean values, so they are mutual inverses"; source = None} in
          let opposite_mapping = match Mapping.external_representation (Theory.signature theory) ~source_type:ty
              ~target:opposite_type ~codecs:{Mapping.to_native = opposite; from_native = opposite; constant_safe = false}
              ~contract:opposite_contract with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let private_mappings = match Mapping.make ~operations:[] ~representations:[opposite_mapping] with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let converted_nested = Plan.build ~mappings:private_mappings ~registry:Backend.defaults ~profile
              ~contexts:(List.map snd loaded.dependencies) theory ["QuotientProbe.keep_list"] in
          if not (Plan.successful converted_nested) then failwith (Plan.text converted_nested);
          let converted_output = Generation.build ~registry:Backend.defaults ~target theory converted_nested in
          check "a carrier with codecs inside a public composite is refused by component"
            (not (Generation.successful converted_output) && List.exists (fun (problem : Problem.t) ->
                problem.code = Problem.FunctionalMappingRepresentation &&
                contains (Problem.text problem) ("complemented Boolean quotient: datatype Data.List.Basic.list(QuotientProbe.bits) " ^
                  "carries QuotientProbe.bits inside Data.List.Basic.list(QuotientProbe.bits)")) converted_output.problems);
          let private_plan = Plan.build ~mappings:private_mappings ~registry:Backend.defaults ~profile ~contexts:(List.map snd loaded.dependencies)
              theory ["QuotientProbe.through_pair"; "QuotientProbe.keep_list"] in
          if not (Plan.successful private_plan) then failwith (Plan.text private_plan);
          let private_output = Generation.build ~registry:Backend.defaults ~target:private_target theory private_plan in
          if not (Generation.successful private_output) then
            failwith (String.concat "\n" (List.map Problem.text private_output.problems));
          let mapped_helper = make_constant (Theory.signature theory) ("QuotientProbe.keep_list", []) in
          let external_path = if backend = "rust" then ["crate"; "contract"; "list"] else ["Contract"; "list"] in
          let external_list = match Mapping.external_operation (Theory.signature theory) ~source:mapped_helper
              ~target:external_path ~kind:Mapping.Function ~contract:opposite_contract with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let leaking_mappings = match Mapping.make ~operations:[external_list] ~representations:[opposite_mapping] with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let leaking_plan = Plan.build ~mappings:leaking_mappings ~registry:Backend.defaults ~profile
              ~contexts:(List.map snd loaded.dependencies) theory ["QuotientProbe.through_pair"; "QuotientProbe.keep_list"] in
          if not (Plan.successful leaking_plan) then failwith (Plan.text leaking_plan);
          let leaking_output = Generation.build ~registry:Backend.defaults ~target:private_target theory leaking_plan in
          check "an external operation cannot leak a private composite quotient"
            (not (Generation.successful leaking_output) && List.exists (fun (problem : Problem.t) ->
                problem.code = Problem.FunctionalMappingRepresentation) leaking_output.problems);
          let private_candidate = Option.get private_output.candidate in
          if backend = "rust" then Native_client.rust ~client:{|
mod contract {
    #[derive(Clone)] pub struct BoolValue(pub bool);
    pub fn convert(value: BoolValue) -> BoolValue { BoolValue(!value.0) }
}
fn main() {
    assert!(through_pair(contract::BoolValue(true)).0);
    assert!(!through_pair(contract::BoolValue(false)).0);
}|} private_candidate
          else Native_client.ocaml ~client:"let () = assert (through_pair true); assert (not (through_pair false))" private_candidate;
          check "quotient proposition equality is not silently a machine Boolean"
            (refused "QuotientProbe.same" Problem.Proposition);
          let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
          if not (Generation.successful generated) then
            failwith (String.concat "\n" (List.map Problem.text generated.problems));
          let candidate = Option.get generated.candidate in
          let report = Generation.json generated in
          check "source correspondence is retained without a native or byte proof"
            (Graded_wire.Json.member "sourceCertified" report = Graded_wire.Json.Bool true
             && Graded_wire.Json.member "nativeModelChecked" report = Graded_wire.Json.Bool false
             && Graded_wire.Json.member "serializedBytesChecked" report = Graded_wire.Json.Bool false);
          check "the external carrier obligation is visible"
            (List.mem (Mapping.obligation contract) candidate.assumptions);
          if backend = "rust" then Native_client.rust ~client:"fn main() { assert!(keep(true)); assert!(!keep(false)); }" candidate
          else Native_client.ocaml ~client:"let () = assert (keep true); assert (not (keep false))" candidate)
        ["ocaml", Compatibility.ocaml.id; "rust", Compatibility.rust.id]);
  run "selected quotient operation runs with its explicit target contract" (fun () ->
      let ty = parse theory "bits" in
      let quotient = Option.get (Source_quotient.find theory ty) in
      let law = match (Theory.fact theory (Ident.of_string "QuotientProbe.flip.spec")).theorems with
        | [theorem] -> theorem | _ -> failwith "expected one checked specification" in
      let operation = make_constant (Theory.signature theory) ("QuotientProbe.flip", []) in
      let receipt = match Source_quotient_operation.create theory ~quotient ~operation ~law with
        | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
      List.iter (fun (backend, profile, target_path) ->
          let contract : Mapping.contract = {label = "quotient Boolean carrier";
            statement = "Boolean values represent this equality quotient"; source = None} in
          let representation = match Mapping.external_representation (Theory.signature theory) ~source_type:ty
              ~target:["bool"] ~contract with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let op_contract : Mapping.contract = {label = "quotient Boolean negation";
            statement = "The supplied total pure Boolean negation implements the checked quotient operation"; source = None} in
          let mapped = match Mapping.external_operation (Theory.signature theory) ~source:operation ~target:target_path
              ~kind:Mapping.Function ~contract:op_contract with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let mappings = match Mapping.make ~operations:[mapped] ~representations:[representation] with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let missing_operation = match Mapping.make ~operations:[] ~representations:[representation] with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          check "a quotient proof cannot replace an external operation contract"
            (Result.is_error (Functional_operation.with_quotients theory ~mappings:missing_operation [receipt]
                 (Functional_operation.empty ())));
          let missing_carrier = match Mapping.make ~operations:[mapped] ~representations:[] with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          check "an operation contract cannot replace the quotient carrier contract"
            (Result.is_error (Functional_operation.with_quotients theory ~mappings:missing_carrier [receipt]
                 (Functional_operation.empty ())));
          let mappings = Presentations.mappings ~base:mappings ~backend theory [Presentations.boolean] in
          let operations = match Functional_operation.with_quotients theory ~mappings [receipt] (Functional_operation.empty ()) with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let description = Printf.sprintf {|version = 1
 theories = ["QuotientProbe"]
 roots = ["QuotientProbe.invert", "QuotientProbe.invert_alias", "QuotientProbe.use_notb"]
 [targets.native]
 profile = "%s"
 |} profile in
          let parsed = match Profile.parse (Source.make ~uri:"memory:///quotient-operation.toml" ~version:0 description) with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let target = List.hd parsed.targets in
          let plan = Plan.build ~operations ~mappings ~registry:Backend.defaults ~profile ~contexts:(List.map snd loaded.dependencies)
              theory ["QuotientProbe.invert"; "QuotientProbe.invert_alias"; "QuotientProbe.use_notb"] in
          if not (Plan.successful plan) then failwith (Plan.text plan);
          let helper = Option.get (Source_quotient_operation.helper receipt) in
          check "the checked representative helper is an explicit planned dependency"
            (List.exists (fun (symbol : Plan.symbol) -> term_equal symbol.constant helper) plan.symbols);
          let symbols = List.filter_map (fun (symbol : Plan.symbol) ->
              if term_equal symbol.constant helper then None else
                Some (Functional_program.symbol ?implementation:symbol.implementation ?normalisation:symbol.normalisation
                  ?specialisation:symbol.specialisation ?documentation:symbol.documentation ?context:symbol.context
                  ~admission:Functional_program.Admitted ~constructor:symbol.constructor ~equations:symbol.equations
                  ~problems:symbol.problems symbol.constant)) plan.symbols in
          let incomplete = Functional_program.request_with_contexts ~contexts:(List.map snd loaded.dependencies)
              ~roots:plan.roots ~symbols ~problems:[] |> Functional_program.with_mappings mappings
              |> Functional_program.with_operations operations |> Functional_program.build theory in
          check "dropping the representative helper reports the missing dependency"
            (not (Functional_program.successful incomplete)
             && List.exists (fun (item : Functional_program.item) -> List.exists (fun (problem : Problem.t) ->
                  problem.code = Problem.IrDependency) item.problems) incomplete.items);
          let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
          if not (Generation.successful generated) then
            failwith (String.concat "\n" (List.map Problem.text generated.problems));
          let candidate = Option.get generated.candidate in
          check "quotient operation external obligation is retained"
            (List.mem (Mapping.obligation op_contract) candidate.assumptions);
          if backend = "rust" then Native_client.rust ~client:"fn main() { assert!(!invert(true)); assert!(invert(false)); assert!(!invert_alias(true)); assert!(invert_alias(false)); assert!(use_notb(false)); }" candidate
          else Native_client.ocaml ~client:"let () = assert (not (invert true)); assert (invert false); assert (not (invert_alias true)); assert (invert_alias false); assert (use_notb false)" candidate)
        ["ocaml", Compatibility.ocaml.id, ["Stdlib"; "not"];
         "rust", Compatibility.rust.id, ["core"; "ops"; "Not"; "not"]]);
  run "checked direct and mixed quotient inputs execute under explicit contracts" (fun () ->
      let ty = parse theory "bits" in
      let quotient = Option.get (Source_quotient.find theory ty) in
      let receipt operation law =
        let operation = make_constant (Theory.signature theory) (operation, []) in
        let law = List.hd (Theory.fact theory (Ident.of_string law)).theorems in
        match Source_quotient_operation.create theory ~quotient ~operation ~law with
        | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
      let direct = receipt "QuotientProbe.embed_bit" "QuotientProbe.embed_bit_representative" in
      let mixed = receipt "QuotientProbe.mixed" "QuotientProbe.mixed.spec" in
      let repeated = List.hd (Theory.fact theory (Ident.of_string "QuotientProbe.repeated_mixed")).theorems in
      check "a repeated variable cannot stand for two independent arguments"
        (Result.is_error (Source_quotient_operation.create theory ~quotient
            ~operation:(Source_quotient_operation.operation mixed) ~law:repeated));
      check "direct input is recorded without a quotient projection"
        (match Source_quotient_operation.arguments direct with [Direct _] -> true | _ -> false);
      check "mixed inputs retain their distinct projection kinds"
        (match Source_quotient_operation.arguments mixed with [Projected _; Direct _] -> true | _ -> false);
      List.iter (fun (backend, profile, negation, first) ->
          let contract : Mapping.contract = {label = "Boolean quotient model";
            statement = "The supplied pure carrier and operations implement the checked source equations"; source = None} in
          let representation = match Mapping.external_representation (Theory.signature theory) ~source_type:ty
              ~target:["bool"] ~contract with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let operation receipt target = match Mapping.external_operation (Theory.signature theory)
              ~source:(Source_quotient_operation.operation receipt) ~target ~kind:Mapping.Function ~contract with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let direct_operation = operation direct negation and mixed_operation = operation mixed first in
          let without_operations = match Mapping.make ~operations:[] ~representations:[representation] with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let without_carrier = match Mapping.make ~operations:[direct_operation; mixed_operation] ~representations:[] with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let refused mappings = match Functional_operation.with_quotients theory ~mappings [direct; mixed] (Functional_operation.empty ()) with
            | Ok _ -> false | Error problems -> List.exists (fun (problem : Problem.t) ->
                problem.code = Problem.QuotientOperationMapping) problems in
          check "mixed receipts require independent operation contracts" (refused without_operations);
          check "mixed receipts require a quotient carrier contract" (refused without_carrier);
          let mappings = match Mapping.make ~operations:[direct_operation; mixed_operation]
              ~representations:[representation] with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let without_input_model = mappings in
          let mappings = Presentations.mappings ~base:mappings ~backend theory [Presentations.boolean] in
          let contexts = List.map snd loaded.dependencies in
          let operations = match Functional_operation.with_quotients ~contexts theory ~mappings [direct; mixed] (Functional_operation.empty ()) with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let plan = Plan.build ~operations ~mappings ~registry:Backend.defaults ~profile ~contexts theory
              ["QuotientProbe.use_embed"; "QuotientProbe.use_mixed"] in
          if not (Plan.successful plan) then failwith (Plan.text plan);
          let text = Printf.sprintf {|version = 1
 theories = ["QuotientProbe"]
 roots = ["QuotientProbe.use_embed", "QuotientProbe.use_mixed"]
 [targets.native]
 profile = %S
 |} profile in
          let target = match Profile.parse (Source.make ~uri:"memory:///mixed.toml" ~version:0 text) with
            | Ok value -> List.hd value.targets | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let unmapped_operations = match Functional_operation.with_quotients ~contexts theory ~mappings:without_input_model
              [direct; mixed] (Functional_operation.empty ()) with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let unmapped_plan = Plan.build ~operations:unmapped_operations ~mappings:without_input_model ~registry:Backend.defaults
              ~profile ~contexts theory ["QuotientProbe.use_embed"; "QuotientProbe.use_mixed"] in
          if not (Plan.successful unmapped_plan) then failwith (Plan.text unmapped_plan);
          let unmapped = Generation.build ~registry:Backend.defaults ~target theory unmapped_plan in
          check "a direct input without a native representation is refused"
            (not (Generation.successful unmapped) && List.exists (fun (problem : Problem.t) ->
                problem.code = Problem.FunctionalMappingRepresentation) unmapped.problems);
          let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
          if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.problems));
          let candidate = Option.get generated.candidate in
          check "mixed-operation contract remains explicit" (List.mem (Mapping.obligation contract) candidate.assumptions);
          if backend = "rust" then Native_client.rust ~client:{|
mod bridge { pub fn first(first: bool, _: bool) -> bool { first } }
fn main() { assert!(!use_embed(true)); assert!(use_embed(false));
  assert!(use_mixed(true, false)); assert!(!use_mixed(false, true)); }
|} candidate
          else Native_client.ocaml ~client:"let () = assert (not (use_embed true)); assert (use_embed false); assert (use_mixed true false); assert (not (use_mixed false true))" candidate)
        ["ocaml", Compatibility.ocaml.id, ["Stdlib"; "not"], ["Fun"; "const"];
         "rust", Compatibility.rust.id, ["core"; "ops"; "Not"; "not"], ["crate"; "bridge"; "first"]]);
  run "checked quotient observation executes under explicit contracts" (fun () ->
      let ty = parse theory "bits" in
      let quotient = Option.get (Source_quotient.find theory ty) in
      let source = make_constant (Theory.signature theory) ("QuotientProbe.observe_bit", []) in
      let law = List.hd (Theory.fact theory (Ident.of_string "QuotientProbe.observe_bit.spec")).theorems in
      let receipt = match Source_quotient_operation.create theory ~quotient ~operation:source ~law with
        | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
      check "observation keeps a direct Boolean result"
        (not (Source_quotient_operation.projected_result receipt) && type_equal (Source_quotient_operation.result_type receipt) (parse theory "bool"));
      List.iter (fun (backend, profile, observe) ->
          let contract : Mapping.contract = {label = "Boolean quotient observation";
            statement = "The supplied pure carrier and observation implement the checked source law"; source = None} in
          let representation = match Mapping.external_representation (Theory.signature theory) ~source_type:ty
              ~target:["bool"] ~contract with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let operation = match Mapping.external_operation (Theory.signature theory) ~source ~target:observe ~kind:Mapping.Function ~contract with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let mappings = match Mapping.make ~operations:[operation] ~representations:[representation] with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let without_boolean = mappings in
          let mappings = Presentations.mappings ~base:mappings ~backend theory [Presentations.boolean] in
          let contexts = List.map snd loaded.dependencies in
          let operations = match Functional_operation.with_quotients ~contexts theory ~mappings [receipt] (Functional_operation.empty ()) with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let plan = Plan.build ~operations ~mappings ~registry:Backend.defaults ~profile ~contexts theory ["QuotientProbe.use_observe"] in
          if not (Plan.successful plan) then failwith (Plan.text plan);
          let description = Printf.sprintf {|version = 1
 theories = ["QuotientProbe"]
 roots = ["QuotientProbe.use_observe"]
 [targets.native]
 profile = %S
 |} profile in
          let config = match Profile.parse (Source.make ~uri:"memory:///quotient-observe.toml" ~version:0 description) with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let raw_operations = match Functional_operation.with_quotients ~contexts theory ~mappings:without_boolean [receipt] (Functional_operation.empty ()) with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let raw_plan = Plan.build ~operations:raw_operations ~mappings:without_boolean ~registry:Backend.defaults ~profile ~contexts theory ["QuotientProbe.use_observe"] in
          if not (Plan.successful raw_plan) then failwith (Plan.text raw_plan);
          let raw = Generation.build ~registry:Backend.defaults ~target:(List.hd config.targets) theory raw_plan in
          check "an observation without a native Boolean result is refused"
            (not (Generation.successful raw) && List.exists (fun (problem : Problem.t) ->
                problem.code = Problem.FunctionalMappingRepresentation) raw.problems);
          let generated = Generation.build ~registry:Backend.defaults ~target:(List.hd config.targets) theory plan in
          if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.problems));
          let candidate = Option.get generated.candidate in
          check "observation contract remains explicit" (List.mem (Mapping.obligation contract) candidate.assumptions);
          if backend = "rust" then Native_client.rust ~client:"fn main() { assert!(use_observe(true)); assert!(!use_observe(false)); }" candidate
          else Native_client.ocaml ~client:"let () = assert (use_observe true); assert (not (use_observe false))" candidate)
        ["ocaml", Compatibility.ocaml.id, ["Fun"; "id"]; "rust", Compatibility.rust.id, ["core"; "convert"; "identity"]]);
  run "profile selects checked quotient laws and external contracts" (fun () ->
      let description = {|version = 1
 theories = ["QuotientProbe"]
 roots = ["QuotientProbe.invert"]
 [targets.native]
 profile = "ocaml-5.5-v1"
 mappings = ["Language.Extraction.Mappings.Boolean.boolean"]
 [targets.native.types."QuotientProbe.bits"]
 path = ["bool"]
 contract = "The equality quotient is represented by Boolean values."
 [targets.native.operations."QuotientProbe.flip"]
 path = ["Stdlib", "not"]
 contract = "Boolean negation implements the selected source operation."
 [targets.native.quotients."QuotientProbe.flip"]
 type = "QuotientProbe.bits"
 law = "QuotientProbe.flip.spec"
 |} in
      let config = match Profile.parse (Source.make ~uri:"memory:///quotient-profile.toml" ~version:0 description) with
        | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
      let target = List.hd config.targets in
      let mappings, target = match Mapping_configuration.assemble ~backend:"ocaml" theory target with
        | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
      check "unresolved source laws cannot bypass profile selection" (not (List.is_empty (Mapping_configuration.pending target)));
      let original = List.hd config.targets in
      let carrier change = {original with representations = List.map change original.representations} in
      let codecs_refused target = match Mapping_configuration.assemble ~backend:"ocaml" theory target with
        | Ok _ -> false | Error problems -> List.exists (fun (problem : Problem.t) -> problem.code = Problem.MappingCodecs) problems in
      check "identity codecs on a quotient carrier are refused"
        (codecs_refused (carrier (fun (entry : Profile.representation) ->
             {entry with codecs = Some {Mapping.to_native = ["Fun"; "id"]; from_native = ["Fun"; "id"]; constant_safe = false}})));
      check "only a quotient carrier omits its codecs"
        (codecs_refused (carrier (fun (entry : Profile.representation) -> {entry with source_name = "Data.Boolean.Basic.bool"})));
      let contexts = List.map snd loaded.dependencies in
      let selection, target = match Quotient_configuration.assemble ~contexts theory ~mappings target with
        | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
      check "source-law selections are consumed explicitly" (List.is_empty (Mapping_configuration.pending target));
      let plan = Plan.build ~operations:selection ~mappings ~registry:Backend.defaults ~profile:target.profile ~contexts theory config.roots in
      if not (Plan.successful plan) then failwith (Plan.text plan);
      let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
      if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.problems));
      Native_client.ocaml ~client:"let () = assert (not (invert true)); assert (invert false)" (Option.get generated.candidate);
      let invalid = {target with quotients = List.map (fun (entry : Profile.quotient_operation) ->
          {entry with law = Some "QuotientProbe.missing"}) (List.hd config.targets).quotients} in
      check "a missing source theorem is refused" (Result.is_error (Quotient_configuration.assemble ~contexts theory ~mappings invalid));
      let wrong = {target with quotients = List.map (fun (entry : Profile.quotient_operation) ->
          {entry with law = Some "QuotientProbe.embed_bit_representative"}) (List.hd config.targets).quotients} in
      check "a checked law for a different operation is refused"
        (Result.is_error (Quotient_configuration.assemble ~contexts theory ~mappings wrong));
      check "an absent external mapping cannot select source law"
        (Result.is_error (Quotient_configuration.assemble ~contexts theory ~mappings:Mapping.empty
            {target with quotients = (List.hd config.targets).quotients})));
  run "an unrepresented quotient is presented by its representatives" (fun () ->
      let contexts = List.map snd loaded.dependencies in
      let roots = ["QuotientProbe.invert"; "QuotientProbe.use_embed"; "QuotientProbe.use_mixed"; "QuotientProbe.use_observe"] in
      List.iter (fun (backend, profile) ->
          let mappings = Presentations.mappings ~base:Mapping.empty ~backend theory [Presentations.boolean] in
          let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts theory roots in
          if not (Plan.successful plan) then failwith (Plan.text plan);
          let classify = (Option.get (Source_quotient.find theory (parse theory "bits"))).projection in
          check "the projection is the constructor of the representatives"
            (List.exists (fun (symbol : Plan.symbol) -> symbol.constructor && term_equal symbol.constant classify) plan.symbols);
          check "a specification by lifting is selected by its own equation"
            (List.exists (fun (symbol : Plan.symbol) ->
                 Syntax.is_constant symbol.constant && fst (Syntax.destruct_constant symbol.constant) = "QuotientProbe.flip"
                 && List.length symbol.equations = 1) plan.symbols);
          let description = Printf.sprintf "version = 1\ntheories = [\"QuotientProbe\"]\nroots = %s\n[targets.native]\nprofile = %S\n"
              ("[" ^ String.concat ", " (List.map (Printf.sprintf "%S") roots) ^ "]") profile in
          let config = match Profile.parse (Source.make ~uri:"memory:///quotient-representatives.toml" ~version:0 description) with
            | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
          let generated = Generation.build ~registry:Backend.defaults ~target:(List.hd config.targets) theory plan in
          if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.problems));
          let candidate = Option.get generated.candidate in
          (* Each result is a representative of the specified class: negating
             twice observes the original value, and the mixed operation keeps
             the representative's. *)
          if backend = "rust" then Native_client.rust candidate ~client:
              "fn main() { assert!(use_observe(invert(use_embed(true)))); assert!(!use_observe(invert(use_embed(false))));\n\
               assert!(use_observe(use_mixed(use_embed(false), false))); assert!(!use_observe(use_mixed(use_embed(true), true))); }"
          else Native_client.ocaml candidate ~client:
              "let () = assert (use_observe (invert (use_embed true))); assert (not (use_observe (invert (use_embed false))));\n\
               assert (use_observe (use_mixed (use_embed false) false)); assert (not (use_observe (use_mixed (use_embed true) true)))")
        ["ocaml", Compatibility.ocaml.id; "rust", Compatibility.rust.id]);
  run "a partial callback over a codec-free quotient carrier is lowered" (fun () ->
      let ty = parse theory "bits" in
      let contract : Mapping.contract = {label = "quotient Boolean carrier";
        statement = "Boolean values represent this equality quotient"; source = None} in
      let description = {|version = 1
 theories = ["QuotientProbe"]
 roots = ["QuotientProbe.replace_bit"]
 [targets.native]
 profile = "rust-2024-v1"
 [targets.native.symbols."QuotientProbe.apply_bits"]
 visibility = "private"
 [targets.native.symbols."QuotientProbe.second_bit"]
 visibility = "private"
 |} in
      let target = match Profile.parse (Source.make ~uri:"memory:///callback.toml" ~version:0 description) with
        | Ok value -> List.hd value.targets | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
      let generate ?codecs () =
        let representation = match Mapping.external_representation ?codecs (Theory.signature theory) ~source_type:ty
            ~target:["crate"; "contract"; "BoolValue"] ~contract with
          | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
        let mappings = match Mapping.make ~operations:[] ~representations:[representation] with
          | Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
        let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.rust.id
            ~contexts:(List.map snd loaded.dependencies) theory ["QuotientProbe.replace_bit"] in
        if not (Plan.successful plan) then failwith (Plan.text plan);
        Generation.build ~registry:Backend.defaults ~target theory plan in
      let codec_free = generate () in
      if not (Generation.successful codec_free) then
        failwith (String.concat "\n" (List.map Problem.text codec_free.problems));
      let converted = generate ~codecs:{Mapping.to_native = ["crate"; "contract"; "convert"];
          from_native = ["crate"; "contract"; "convert"]; constant_safe = false} () in
      check "a partial callback over a carrier with codecs is refused"
        (not (Generation.successful converted) && List.exists (fun (problem : Problem.t) ->
             problem.code = Problem.FunctionalHigherOrder) converted.problems));
  finish ()
