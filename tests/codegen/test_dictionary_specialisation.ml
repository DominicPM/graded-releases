(** A dictionary-polymorphic helper called at a closed dictionary prefix is
    planned and lowered as its own specialised symbol, once per prefix. *)
open Graded
open Graded_codegen
open Check
module F = Functional_operation
module I = Functional_ir

let () =
  if not (Array.length Sys.argv = 2 && Sys.argv.(1) = "--bounded-child") then begin
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 600.)
        ~description:"dictionary specialisation" ~program:Sys.executable_name
        ~arguments:["--bounded-child"] () in
    print_string result.output;
    exit (match result.status with Unix.WEXITED code -> code | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> 1)
  end
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let loaded = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "Specialisation" {|theory Specialisation where
import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
open import Data.Boolean.Basic
open import Data.Word.Ring
open import Data.Word.Type
import Language.Extraction.Mappings.UnsignedWord
open import Sets.Finite.Dimension

/// Double a word of any width.
def double : dimension α ⇒ word α → word α where double x = x + x

/// Double a word twice, through the width-polymorphic helper.
def quadruple : dimension α ⇒ word α → word α where quadruple x = double (double x)

/// At twelve bits.
def double12 : word 12 → word 12 where double12 x = double x

/// At sixty-four bits.
def double64 : word 64 → word 64 where double64 x = double x

/// Through two polymorphic helpers at twelve bits.
def quadruple12 : word 12 → word 12 where quadruple12 x = quadruple x

data bit = Off | On
class action α where transform : α → α
instance action bit where
  def transform : bit → bit where transform value = value
by truth

def apply_action : action α ⇒ (α → α) → α → α where
  apply_action f x = f (transform x)

def apply_bit : (bit → bit) → bit → bit where
  apply_bit f x = apply_action f x

/// A function and a value, held together as one input matched by a pattern.
fun apply_held : action α ⇒ (α → α) × α → α where
  apply_held (f, x) = f (transform x)

/// A function and a value, held together as one input taken whole.
def apply_whole : action α ⇒ (α → α) × α → α where
  apply_whole held = fst held (transform (snd held))

fun choose_bit : action α ⇒ bool → α → α where
  choose_bit True x = x |
  choose_bit False x = transform x

def choose_bit_instance : bool → bit → bit where
  choose_bit_instance flag value = choose_bit flag value

/// A width-polymorphic helper given by two equations.
fun choose : dimension α ⇒ bool → word α → word α where
  choose True x = x |
  choose False x = x + x

/// At twelve bits.
def choose12 : bool → word 12 → word 12 where choose12 b x = choose b x
|}
let theory = loaded.theory
let contexts = List.map snd loaded.dependencies
let profile = chosen (Profile.parse (Source.make ~uri:"memory:///specialisation.toml" ~version:0 {|version = 1
theories = ["Specialisation"]
roots = ["Specialisation.double12"]
[targets.native]
profile = "rust-2024-v1"
mappings = ["Language.Extraction.Mappings.UnsignedWord.word_view"]
|}))
let mappings, _ = chosen (Mapping_configuration.assemble ~backend:"rust" theory (List.hd profile.targets))
let plan names =
  Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts theory
    (List.map (fun name -> "Specialisation." ^ name) names)
let head term = match fst (Syntax.strip_applications term) with
  | Kernel.Constant (symbol, _) -> symbol.name | _ -> ""
let specialised (built : Plan.t) name = List.filter (fun (symbol : Plan.symbol) ->
    not (Syntax.is_constant symbol.constant) && head symbol.constant = "Specialisation." ^ name) built.symbols
let named (built : Plan.t) name = List.exists (fun (symbol : Plan.symbol) -> head symbol.constant = name) built.symbols
let rec nodes (expression : I.expression) = expression :: List.concat_map nodes (I.children expression)
let additions (code : I.t) = List.length (List.filter (fun (expression : I.expression) ->
    match expression.node with I.Operation (operation, _) -> F.kind operation = F.Unsigned_addition | _ -> false)
    (nodes code.body))
let width operation = (Unsigned_addition_reference.entry (Option.get (F.addition operation))).width

let () =
  run "each closed dictionary prefix is its own symbol" (fun () ->
      let built = plan ["double12"; "double64"; "quadruple12"] in
      check "the plan is admitted" (Plan.successful built);
      check "the plan reports its specialised symbols"
        (ignore (Graded_wire.Json.encode (Plan.json built)); String.length (Plan.text built) > 0);
      check "one specialised helper per width" (List.length (specialised built "double") = 2);
      check "a nested polymorphic call is specialised in turn"
        (List.length (specialised built "quadruple") = 1);
      check "no dictionary constructor is planned"
        (not (List.exists (named built) ["Sets.Finite.Dimension.dimension_double"; "Sets.Finite.Dimension.dimension_unit"]));
      check "no unspecialised polymorphic helper is planned"
        (not (List.exists (fun (symbol : Plan.symbol) -> Syntax.is_constant symbol.constant
             && List.mem (head symbol.constant) ["Specialisation.double"; "Specialisation.quadruple"]) built.symbols));
      check "the additions are discovered at both widths"
        (List.sort compare (List.map width (F.discovered built.operations)) = [12; 64]);
      let program = Functional_program.build theory (Plan.functional_selection built) in
      check "the program lowers" (Functional_program.successful program);
      check "execution validation accepts it" (Result.is_ok (Functional_program.validate_execution program));
      let code name = List.filter_map (fun (definition : Functional_program.definition) ->
          if head definition.code.source = "Specialisation." ^ name then Some definition.code else None) program.order in
      check "each specialised helper adds natively"
        (List.for_all (fun code -> additions code = 1 && code.I.parameters <> []) (code "double"));
      check "a specialised helper has no dictionary parameter"
        (List.for_all (fun (code : I.t) -> List.length code.parameters = 1) (code "double" @ code "quadruple"));
      check "a caller calls the specialised helper"
        (List.for_all (fun (code : I.t) -> List.exists (fun global -> head global = "Specialisation.double"
             && not (Syntax.is_constant global)) code.globals) (code "double12" @ code "double64" @ code "quadruple")));
  run "dictionary specialisation retains and enforces its exact source receipt" (fun () ->
      let built = plan ["double12"; "double64"] in
      let nodes = specialised built "double" in
      check "both dictionary instances retain receipts"
        (List.length nodes = 2 && List.for_all (fun (node : Plan.symbol) -> Option.is_some node.specialisation) nodes);
      match nodes with
      | [first; second] ->
          let check_rejected name symbol =
            let program = Functional_program.build theory
                (Functional_program.request_with_contexts ~contexts ~roots:[symbol.Functional_program.constant]
                   ~symbols:[symbol] ~problems:[]) in
            check name (List.exists (fun (item : Functional_program.item) ->
                List.exists (fun problem -> problem.Problem.code = Problem.SpecialisationBinding) item.problems)
                program.items) in
          let forged ?specialisation (node : Plan.symbol) =
            Functional_program.symbol ?specialisation ?normalisation:node.normalisation ?context:node.context
              ~admission:Admitted ~constructor:false ~equations:node.equations ~problems:[] node.constant in
          check_rejected "missing receipt is rejected" (forged first);
          check_rejected "another dictionary instance's receipt is rejected"
            (forged ~specialisation:(Option.get second.specialisation) first)
      | _ -> failwith "expected two specialised dictionary instances");
  run "each specialised helper gets its own native declaration" (fun () ->
      let built = plan ["double12"; "double64"] in
      let generate backend placement =
        let profile = chosen (Profile.parse (Source.make ~uri:"memory:///specialisation.toml" ~version:0 (Printf.sprintf {|version = 1
theories = ["Specialisation"]
roots = ["Specialisation.double12", "Specialisation.double64"]
[targets.native]
profile = "%s"
mappings = ["Language.Extraction.Mappings.UnsignedWord.word_view"]
%s|} (if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id) placement))) in
        let target = List.hd profile.targets in
        let mappings, target = chosen (Mapping_configuration.assemble ~backend theory target) in
        let built = Plan.build ~mappings ~registry:Backend.defaults ~profile:(List.hd profile.targets).profile ~contexts theory
            ["Specialisation.double12"; "Specialisation.double64"] in
        Generation.build ~registry:Backend.defaults ~target theory built in
      let source (generated : Generation.t) = match generated.candidate with
        | None -> ""
        | Some candidate -> String.concat "\n" (List.filter_map (fun (artifact : Native.artifact) ->
            if artifact.role = Native.Source then Some artifact.contents else None) candidate.artifacts) in
      let contains text fragment =
        let n = String.length fragment in
        let rec scan index = index + n <= String.length text && (String.sub text index n = fragment || scan (index + 1)) in
        scan 0 in
      check "the plan is admitted" (Plan.successful built);
      let rust = generate "rust" "" in
      check "Rust generation succeeds" (Generation.successful rust);
      check "Rust names each helper by its width"
        (contains (source rust) "fn double_64(x: u64)"
         && contains (source rust) "fn double_12(x: u16)");
      let ocaml = generate "ocaml" "" in
      check "OCaml generation succeeds" (Generation.successful ocaml);
      check "OCaml names each helper by its width"
        (contains (source ocaml) "let double_64 " && contains (source ocaml) "let double_12 ");
      let placed = generate "rust" {|[targets.native.symbols."Specialisation.double"]
modules = ["helpers"]
visibility = "crate"
|} in
      check "a bare selector places every specialisation"
        (Generation.successful placed && contains (source placed) "mod helpers"));
  run "saturated callable helpers specialise and run" (fun () ->
      let generate backend =
        let profile = chosen (Profile.parse (Source.make ~uri:"memory:///callback.toml" ~version:0 (Printf.sprintf {|version = 1
theories = ["Specialisation"]
roots = ["Specialisation.apply_bit"]
[targets.native]
profile = "%s"
|} (if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id)))) in
        let target = List.hd profile.targets in
        let mappings, target = chosen (Mapping_configuration.assemble ~backend theory target) in
        let built = Plan.build ~mappings ~registry:Backend.defaults ~profile:target.profile ~contexts theory
            ["Specialisation.apply_bit"] in
        check "the closed dictionary helper is specialised" (List.length (specialised built "apply_action") = 1);
        if not (Plan.successful built) then failwith (Plan.text built);
        let generated = Generation.build ~registry:Backend.defaults ~target theory built in
        if not (Generation.successful generated) then
          failwith (String.concat "\n" (List.map Problem.text generated.problems));
        Option.get generated.candidate in
      Native_client.ocaml ~client:{|let () = assert (apply_bit (fun _ -> On) Off = On)|} (generate "ocaml");
      Native_client.rust ~client:{|fn main() { assert!(matches!(apply_bit(&|_| Bit::On, Bit::Off), Bit::On)); }|} (generate "rust"));
  (* Each is exported at its instance, so its input, a pair holding a
     function, is the specialised root's own. *)
  run "a helper whose input holds a function specialises and runs" (fun () ->
      List.iter (fun helper ->
          let root = "Specialisation." ^ helper ^ " : (bit → bit) × bit → bit" in
          let profile = chosen (Profile.parse (Source.make ~uri:"memory:///held.toml" ~version:0 (Printf.sprintf {|version = 1
theories = ["Specialisation"]
roots = ["%s"]
[targets.native]
profile = "%s"
|} root Compatibility.ocaml.id))) in
          let mappings, target = chosen (Mapping_configuration.assemble ~backend:"ocaml" theory (List.hd profile.targets)) in
          let built = Plan.build ~mappings ~registry:Backend.defaults ~profile:target.profile ~contexts theory [root] in
          if not (Plan.successful built) then failwith (Plan.text built);
          check (helper ^ " is specialised") (List.length (specialised built helper) = 1);
          let generated = Generation.build ~registry:Backend.defaults ~target theory built in
          if not (Generation.successful generated) then
            failwith (String.concat "\n" (List.map Problem.text generated.problems));
          Native_client.ocaml ~client:(Printf.sprintf "let () = assert (%s_bit (Pair ((fun _ -> On), Off)) = On)" helper)
            (Option.get generated.candidate))
        ["apply_held"; "apply_whole"]);
  run "a multi-equation helper retains its dictionary evidence" (fun () ->
      let built = plan ["choose12"] in
      check "the pattern equations specialise" (Plan.successful built);
      match specialised built "choose" with
      | [node] ->
          let receipt = Option.get node.specialisation in
          check "the selected source and dictionary receipt revalidate"
            (Result.is_ok (Source_specialisation.validate (Source_specialisation.create ~contexts theory) receipt));
          let source = Source_specialisation.source receipt in
          let ghost = Kernel.make_variable ("unused", Kernel.make_type_variable "Empty") in
          let equations = List.map (Logic.generalise ghost) source.equations in
          let bad = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:source.constant
              ~equations ~origin:source.origin) in
          let implementations = chosen (Equation_bundle.select
              [chosen (Equation_bundle.make ~name:"unused-pattern-binder" [bad])]) in
          let catalog = Source_specialisation.create ~implementations ~contexts theory in
          check "potentially empty unused binders are not dropped"
            (Result.is_error (Source_specialisation.specialise catalog node.constant));
          let rec branches theorem =
            let proposition = Kernel.conclusion theorem in
            if Syntax.is_forall proposition then
              let variables, theorem = Logic.specialise_all_variables [] theorem in
              List.map (Logic.generalise_list variables) (branches theorem)
            else if Syntax.is_conjunction proposition then
              branches (Logic.left_conjunct theorem) @ branches (Logic.right_conjunct theorem)
            else [theorem] in
          let branches = List.concat_map branches source.equations in
          let first = List.hd branches in
          let variables, equation = Logic.specialise_all_variables [] first in
          let left, right = Syntax.destruct_equation (Kernel.conclusion equation) in
          let ignored = Kernel.variant (Kernel.conclusion equation :: variables)
              (Kernel.make_variable ("unused", Kernel.type_of left)) in
          let trap = Kernel.make_application (Kernel.make_abstraction (ignored, right), left) in
          let dangerous = Kernel.transitivity equation (Conversion.sym (Conversion.beta_conversion trap))
              |> Logic.generalise_list variables in
          let bad = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:source.constant
              ~equations:(dangerous :: List.tl branches) ~origin:source.origin) in
          let implementations = chosen (Equation_bundle.select
              [chosen (Equation_bundle.make ~name:"strict-recursive-pattern" [bad])]) in
          let catalog = Source_specialisation.create ~implementations ~contexts theory in
          check "a beta redex cannot discard a strict recursive call"
            (Result.is_error (Source_specialisation.specialise catalog node.constant))
      | _ -> failwith "expected one specialised pattern helper");
  run "a specialised non-decreasing self-call needs recursion evidence" (fun () ->
      let built = plan ["choose_bit_instance"] in
      let node = match specialised built "choose_bit" with [node] -> node | _ -> failwith "missing bit helper" in
      let source = Source_specialisation.source (Option.get node.specialisation) in
      let rec branches theorem =
        let proposition = Kernel.conclusion theorem in
        if Syntax.is_forall proposition then
          let variables, theorem = Logic.specialise_all_variables [] theorem in
          List.map (Logic.generalise_list variables) (branches theorem)
        else if Syntax.is_conjunction proposition then
          branches (Logic.left_conjunct theorem) @ branches (Logic.right_conjunct theorem)
        else [theorem] in
      let branches = List.concat_map branches source.equations in
      let variables, equation = Logic.specialise_all_variables [] (List.hd branches) in
      let left, _ = Syntax.destruct_equation (Kernel.conclusion equation) in
      let looping = Conversion.reflexive left |> Logic.generalise_list variables in
      let bad = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:source.constant
          ~equations:(looping :: List.tl branches) ~origin:source.origin) in
      let implementations = chosen (Equation_bundle.select
          [chosen (Equation_bundle.make ~name:"nondecreasing-pattern-recursion" [bad])]) in
      let selected = Plan.build ~implementations ~registry:Backend.defaults
          ~profile:Compatibility.rust.id ~contexts theory ["Specialisation.choose_bit_instance"] in
      let program = Functional_program.build theory (Plan.functional_selection selected) in
      check "specialised self-calls still require a structural recursion receipt"
        ((program.requires_recursion <> [] || program.recursion_problems <> []) &&
          match Functional_program.validate_execution program with
          | Ok () -> false
          | Error errors -> List.exists (fun error -> error.Problem.code = Problem.FunctionalRecursion) errors));
  finish ()
