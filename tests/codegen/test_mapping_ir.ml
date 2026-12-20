(** Opaque scalar views retain source proofs without inventing constructors. *)
open Graded
open Graded_codegen
open Check
module R = Native_mapping_registry
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let source = {|theory MappingIR where
import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
import Arithmetic.Natural.Division
open import Data.Word.Type
open import Language.Extraction.BitVector
open import Language.Extraction.Mappings.Word
open import Sets.Finite.Dimension

|} ^ Word_views.declaration ~width:4 ~rust:"8" ~ocaml:"63" () ^ "\n"
  ^ Word_views.declaration ~width:5 ~rust:"8" ~ocaml:"63" () ^ {|
def keep : word 4 → word 4 where keep value = value
/// This point-free alias must retain its original checked selection.
def kept : word 4 → word 4 where kept = keep
data box α = Box α
def nested : word 4 → box (word 4) → word 4 where nested value ignored = value
def callback : (word 4 → word 4) → word 4 → word 4 where callback operation value = operation value
data bit = Low | High
fun choose : bit → word 4 → word 4 → word 4 where
  choose Low left right = left |
  choose High left right = right
def literal : word 4 where literal = from_natural Zero
def inspect : word 4 → ℕ where inspect value = unsigned value

/// Functions on a singleton have the same actual range and roundtrips.
def function_encode : (unit → word 4) → ℕ where function_encode value = unsigned (value ())
def function_decode : ℕ → unit → word 4 where function_decode value ignored = from_natural value
lemma function_view:
  shows natural_representation Prelude.Addition.plus_nat.add powers_of_two (mod)
    4 function_encode function_decode
using word_4_natural_representation
by (auto simp: natural_representation.def function_encode.def function_decode.def)
def apply_function : (unit → word 4) → unit → word 4 where apply_function operation value = operation value
|}
let foundation = Foundation.create (Bootstrap.create ())
let loaded = Library_fixture.load_text foundation "MappingIR" source
let theory = loaded.theory
let contexts = theory :: List.map snd loaded.dependencies
let package = List.find (fun (entry:R.entry) -> entry.width=4)
    (List.filter_map Native_unsigned_package.project (Target_mapping_registry.entries (Theory.environment theory).target_mappings))
let target = R.target package ~backend:"rust"
let mappings package = chosen (Mapping.make_entries [Mapping_unsigned.pack package target])
let build ?(world=World.intuitionistic) mappings names =
  let plan = Plan.build ~world ~mappings ~registry:Backend.defaults ~profile:Compatibility.rust.id
      ~contexts theory (List.map (fun name -> "MappingIR." ^ name) names) in
  plan, Functional_program.build ~world theory (Plan.functional_selection plan)
let has code problems = List.exists (fun (problem:Problem.t) -> problem.code=code) problems
let planned code (plan:Plan.t) = has code (plan.problems @
    List.concat_map (fun (symbol:Plan.symbol) -> symbol.problems) plan.symbols)
let word = Parser.parse_type (Theory.syntax theory) ~scope:(Theory.scope theory) "word 4"
(* Without an admitted view, [word 4] is presented only as the comprehension it
   is, a subtype of ℕ; with one, the view is its only presentation. *)
let comprehension (program:Functional_program.t) =
  program.order <> [] && List.for_all (fun (definition:Functional_program.definition) ->
      Option.is_some (Functional_ir.subtype definition.code word)) program.order
let viewed (program:Functional_program.t) =
  program.order <> [] && List.for_all (fun (definition:Functional_program.definition) ->
      definition.code.subtypes = []) program.order
let recover name =
  let constant = Kernel.make_constant (Theory.signature theory) ("MappingIR." ^ name, []) in
  let identity = match constant with Kernel.Constant (identity, _) -> identity | _ -> assert false in
  let code = Option.get (Code_registry.find (Theory.environment theory).code identity) in
  chosen (Functional_lower.compile ~syntax:(Theory.syntax theory) ~mappings:(mappings package)
      ~equations:[code.equations] theory constant)
let () =
  run "exact checked scalar views support identities and original helper aliases" (fun () ->
      let _, plain = build Mapping.empty ["keep"] in
      check "without a checked view the source type is only its comprehension" (comprehension plain);
      let selected = mappings package in
      let plan, program = build selected ["keep";"kept"] in
      check "the actual first-order closure is admitted" (Plan.successful plan && Functional_program.successful program
        && Functional_program.validate_execution program=Ok () && List.length program.order=2);
      check "the selected view takes precedence over the comprehension" (viewed program);
      check "neither the opaque carrier nor its dimension becomes a datatype"
        (program.datatypes=[] && program.constructors=[]);
      check "source correspondence remains closed at its actual world"
        (List.for_all (fun (definition:Functional_program.definition) ->
          let theorem = definition.code.correspondence in
          Kernel.hypotheses theorem=[] && Kernel.context theorem=[] &&
          (Kernel.grade theorem)=World.intuitionistic) program.order);
      check "the same mapping selection is retained" (plan.mappings==selected && program.mappings==selected));
  run "opaque positions cannot hide behind a previously visited scalar instance" (fun () ->
      List.iter (fun name ->
          let plan, program = build (mappings package) [name] in
          check "nested and callback positions are explicitly refused"
            (not (Plan.successful plan) && not (Functional_program.successful program) &&
             planned Problem.MappingPosition plan)) ["nested";"callback"]);
  run "direct IR callers cannot bypass mapped signature and callable-result checks" (fun () ->
      List.iter (fun name ->
          check "the independently checked source receipt still needs a scalar boundary"
            (match Functional_ir.lower ~mappings:(mappings package) theory (recover name) with
             | Error problems -> has Problem.MappingPosition problems | Ok _ -> false)) ["nested";"callback";"kept"]);
  run "a representation law grants no match or literal implementation" (fun () ->
      let _, program = build (mappings package) ["choose"] in
      check "a match on another type may choose between viewed values"
        (Functional_program.successful program);
      check "a protected source decoder cannot become an opaque literal"
        (match Functional_ir.lower ~mappings:(mappings package) theory (recover "literal") with
         | Error problems -> has Problem.MappingExpression problems | Ok _ -> false);
      check "source encoding is an operation, not an identity alias"
        (match Functional_ir.lower ~mappings:(mappings package) theory (recover "inspect") with
         | Error problems -> has Problem.MappingExpression problems | Ok _ -> false));
  run "provider spelling and unrelated exact instances cannot admit opaque types" (fun () ->
      let fake = Mapping_entry.provider ~name:"checked-unsigned-view"
          ~subject:(fun () -> Mapping_entry.Representation package.source_type)
          ~validate:(fun _ () -> Ok ()) ~evidence:(fun () -> [])
          ~protection:(fun () -> {Mapping_entry.types=[];terms=[]}) in
      let fake = chosen (Mapping.make_entries [Mapping_entry.pack fake ()]) in
      let _, program = build fake ["keep"] in
      check "an unknown provider has no type admission authority" (comprehension program);
      let other = List.find (fun (entry:R.entry) -> entry.width=5) (List.filter_map Native_unsigned_package.project (Target_mapping_registry.entries (Theory.environment theory).target_mappings)) in
      let other_target = R.target other ~backend:"rust" in
      let other = chosen (Mapping.make_entries [Mapping_unsigned.pack other other_target]) in
      let _, program = build other ["keep"] in
      check "a checked view for another dimension does not generalize" (comprehension program));
  run "source correspondence does not inherit a representation certificate's world" (fun () ->
      let certificate = {package.certificate with
        theorem=Kernel.lift (World.classical) package.certificate.theorem} in
      let classical = R.make (Theory.signature theory) ~name:package.name ~source_type:package.source_type
          ~width:package.width ~encode:package.encode ~decode:package.decode ~model:package.model
          ~certificate ~width_equality:package.width_equality ~requests:package.requests ~origin:package.origin in
      let selected = mappings classical in
      let plan, program = build selected ["keep"] in
      check "current I requests do not inherit a C admission"
        (not (Plan.successful plan) && not (Functional_program.successful program));
      let plan, program = build ~world:World.classical selected ["keep"] in
      check "the C view may carry an independently I-graded identity proof"
        (Plan.successful plan && Functional_program.successful program &&
         List.for_all (fun (definition:Functional_program.definition) ->
           (Kernel.grade definition.code.correspondence)=World.intuitionistic) program.order));
  run "an exact checked callable view is refused before arrow decomposition" (fun () ->
      let fact = Theory.fact theory (Ident.of_string "MappingIR.function_view") in
      let theorem = List.hd fact.theorems in
      let encode, decode = match snd (Syntax.strip_applications (Kernel.conclusion theorem)) with
        | [_;_;_;_;encode;decode] -> encode, decode | _ -> assert false in
      let source_type, _ = Syntax.destruct_function_type (Kernel.type_of encode) in
      let callable = R.make (Theory.signature theory) ~name:(Ident.of_string "MappingIR.callable")
          ~source_type ~width:4 ~encode ~decode ~model:package.model
          ~certificate:{fact=fact.name;theorem;origin=None} ~width_equality:package.width_equality
          ~requests:package.requests ~origin:None in
      let selected = mappings callable in
      check "a genuine generic function-source package validates"
        (Option.is_some (chosen (Mapping_unsigned.resolve (Mapping_entry.context theory) selected source_type)));
      let plan, _ = build selected ["apply_function"] in
      check "planning does not decompose away the mapped callable subject" (planned Problem.MappingPosition plan);
      check "direct IR admission also rejects the exact callable subject first"
        (match Functional_ir.lower ~mappings:selected theory (recover "apply_function") with
         | Error problems -> has Problem.MappingPosition problems | Ok _ -> false));
  finish ()
