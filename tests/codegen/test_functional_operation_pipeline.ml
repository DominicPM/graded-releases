(** One exact selected operation joins ordinary dependency-complete recovery. *)
open Graded
open Graded_codegen
open Check
open Kernel
open Syntax
module F = Functional_operation
module U = Unsigned_addition_reference
module R = Native_mapping_registry
let () =
  if not (Array.length Sys.argv = 2 && Sys.argv.(1) = "--bounded-child") then begin
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 120.)
        ~description:"functional source-operation pipeline" ~program:Sys.executable_name
        ~arguments:["--bounded-child"] () in
    print_string result.output;
    exit (match result.status with Unix.WEXITED code -> code | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> 1)
  end
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let loaded = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "OperationPipeline" {|theory OperationPipeline where
import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
open import Data.Word.Ring
open import Data.Word.Type
open import Language.Extraction.Mappings.UnsignedWord
open import Language.Extraction.NaturalEvaluation
open import Sets.Finite.Dimension
def keep32 : word 32 → word 32 where keep32 value = value
def add32 : word 32 → word 32 → word 32 where add32 left right = left + right
def with_helper : word 32 → word 32 → word 32 where with_helper left right = keep32 left + right
|}
let theory = loaded.theory
let contexts = List.map snd loaded.dependencies
let signature = Theory.signature theory
let named name = make_constant signature ("OperationPipeline." ^ name, [])
let entry = Word_views.instance (Word_views.library_view loaded) 32
let dimension = match snd (strip_applications entry.decode) with [dimension] -> dimension | _ -> assert false
let binary = make_function_type (entry.source_type, make_function_type (entry.source_type, entry.source_type))
let head = make_constant_at_type signature ("Data.Word.Ring.plus_word.add", make_function_type (type_of dimension, binary))
let source = make_application (head, dimension)
let receipt = chosen (U.create ~contexts theory ~entry source)
let mappings = chosen (Mapping.make_entries [Mapping_unsigned.pack entry
    (R.target entry ~backend:"rust")])
let operations = chosen (F.select ~contexts theory ~mappings [receipt])
let plan ?implementations ?(operations = operations) name =
  Plan.build ?implementations ~operations ~mappings ~registry:Backend.defaults ~profile:Compatibility.rust.id
    ~contexts theory ["OperationPipeline." ^ name]
let failures program = String.concat "\n" (List.map Problem.text program.Functional_program.problems)
let program plan =
  let result = Functional_program.build theory (Plan.functional_selection plan) in
  if not (Functional_program.successful result) then failwith (failures result);
  result
let find program name = List.find (fun (definition : Functional_program.definition) ->
    term_equal definition.code.source (named name)) program.Functional_program.order
let () =
  run "one real selected operation has exact source correspondence" (fun () ->
      let selected = plan "add32" in
      check "plan omits only certified implementation internals"
        (Plan.successful selected && List.length selected.symbols = 1 && (List.hd selected.symbols).dependencies = []);
      let result = program selected in
      let code = (find result "add32").code in
      (* The plan extends the caller's selection with discovery at the
         selected view; that one selection then reaches the program and IR. *)
      check "same immutable selection retained end to end"
        (F.same_selection selected.operations result.operations && F.same_selection selected.operations code.operations);
      check "body is a typed operation with exact ordered parameters" (match code.body.node, code.parameters with
        | Operation (operation, [{node = Local left; _}; {node = Local right; _}]), [first; second] ->
            Option.fold ~none:false ~some:(fun found -> found == receipt) (F.addition operation) && left.id = first.id && right.id = second.id
        | _ -> false);
      let reconstructed = chosen (Functional_ir.pure_term code.body) in
      check "exact source application is reconstructed"
        (term_equal reconstructed (make_applications (source, List.map (fun (p : Functional_ir.binding) -> p.variable) code.parameters)));
      let symbol = (find result "add32").symbol in
      let presentation = Option.map (fun receipt -> chosen
          (Equation_bundle.presentation (Theory.syntax theory) (Source_normalisation.entry receipt))) symbol.normalisation in
      let recovered = chosen (Functional_lower.compile ~mappings ?presentation ~equations:symbol.equations
          theory (named "add32")) in
      check "IR preserves the original recovered alpha correspondence"
        (alpha_equal (conclusion code.correspondence) (conclusion recovered.correspondence));
      check "an unselected operation is only a call of its planned specialised instance"
        (match Functional_ir.lower ~mappings ~contexts ~interpreted:[source] theory recovered with
         | Ok unselected -> List.equal term_equal unselected.globals [source] &&
             (match unselected.body.node with
              | Functional_ir.Apply ({node = Apply ({node = Global global; _}, _); _}, _) -> term_equal global source
              | _ -> false)
         | Error _ -> false);
      check "nonrecursive execution revalidates selected source evidence"
        (Functional_program.acyclic result && Result.is_ok (Functional_program.validate_execution result)));
  run "ordinary operand helpers remain real dependency requirements" (fun () ->
      let selected = plan "with_helper" in
      check "ordinary helper remains in the dependency graph"
        (List.exists (fun (node : Plan.symbol) -> term_equal node.constant (named "keep32")) selected.symbols);
      let result = program selected in
      check "IR retains ordinary operand globals"
        (List.exists (term_equal (named "keep32")) (find result "with_helper").code.globals);
      check "ordinary helper retains dependency-first execution account"
        (Result.is_ok (Functional_program.validate_execution result));
      let symbols = selected.symbols |> List.filter (fun (node : Plan.symbol) -> not (term_equal node.constant (named "keep32")))
        |> List.map (fun (node : Plan.symbol) -> Functional_program.symbol ?implementation:node.implementation
            ?normalisation:node.normalisation ?context:node.context ~admission:Functional_program.Admitted
            ~constructor:node.constructor ~equations:node.equations ~problems:node.problems node.constant) in
      let request = Functional_program.request_with_contexts ~contexts ~roots:selected.roots ~symbols ~problems:[]
        |> Functional_program.with_mappings mappings |> Functional_program.with_operations operations
        |> Functional_program.with_original_selection ~implementations:Equation_bundle.empty in
      let incomplete = Functional_program.build theory request in
      check "missing ordinary helper still fails dependency admission"
        (not (Functional_program.successful incomplete) && Result.is_error (Functional_program.validate_execution incomplete)));
  run "unmatched source self loops remain unproved recursion" (fun () ->
      let constant = named "keep32" in
      let original = chosen (Source_selection.resolve (Source_selection.create ~contexts theory) constant) in
      let value = make_variable ("value", entry.source_type) in
      let equation = Logic.generalise value (Conversion.reflexive (make_application (constant, value))) in
      let selected = chosen (Equation_bundle.entry signature ~constant ~equations:[equation] ~origin:original.origin) in
      let implementations = chosen (Equation_bundle.select [chosen (Equation_bundle.make ~name:"self-loop" [selected])]) in
      let selected = plan ~implementations "keep32" in
      check "self edge remains in Plan"
        (List.exists (fun (node : Plan.symbol) -> List.exists (term_equal constant) node.dependencies) selected.symbols);
      let result = Functional_program.build theory (Plan.functional_selection selected) in
      check "self loop has no invented operational account"
        (Result.is_error (Functional_program.validate_execution result)));
  finish ()
