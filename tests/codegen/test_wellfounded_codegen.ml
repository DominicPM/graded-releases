(** Checked functional induction of a binary-word decoder. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "WordClient" {|theory WordClient where
open import Arithmetic.Natural.Basic
open import Data.Boolean.Basic
open import Data.Codec.BinaryWord
open import Data.List.Basic
open import Language.Extraction.Recursion

/// Decode a binary-word natural.
def decode_word : ℕ → list bool where decode_word bits = decode bits

/// A deliberately non-progressing alternative equation.
lemma selected_loop:
  shows decode n = decode n
by simp
|}

let generate ?(root = "WordClient.decode_word") ?implementations backend =
  let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
  let roots = [root] in
  let plan = Plan.build ?implementations ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let parsed = chosen (Profile.parse (Source.make ~uri:"memory:///word.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["WordClient"]
roots = [%S]
[targets.test]
profile = %S
|} root profile))) in
  let target = List.hd parsed.targets in
  let span = Source.whole (Source.make ~uri:"memory:///flat.toml" ~version:0 "") in
  let discovered = Generation.build ~registry:Backend.defaults ~target theory plan in
  let program = match discovered.functional with
    | Some program -> program
    | None -> failwith (String.concat "\n" (List.map Problem.text discovered.problems)) in
  if Option.is_some implementations && not (Generation.successful discovered) then
    failwith (String.concat "\n" (List.map Problem.text discovered.problems));
  let recursive = List.find (fun (item : Functional_program.definition) ->
      Symbol_reference.name item.code.source = "Data.Codec.BinaryWord.decode") program.order in
  let receipt = Option.get recursive.recursion in
  check "functional induction remains checked source evidence"
    (match Functional_recursion.functional_induction receipt with
     | Some theorem -> Kernel.hypotheses theorem = [] && Kernel.context theorem = []
     | None -> false);
  let names = program.order |> List.map (fun (item : Functional_program.definition) -> Symbol_reference.name item.code.source)
    |> List.sort_uniq String.compare in
  let symbols = List.map (fun constant -> Profile.{constant; name = None; file = None; modules = Some [];
    visibility = None; parameters = None; source = span; selector_source = span}) names in
  let target = {target with symbols} in
  let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

let () =
  run "the eliminator of the primitive numbers is selected from the foundation" (fun () ->
      let selection = Source_selection.create ~contexts theory in
      let eliminator = Kernel.make_constant (Theory.signature theory) ("nat.case", []) in
      check "every retained context shares the foundation's eliminator"
        (Source_selection.declaring selection eliminator = Source_selection.Foundation);
      let selected = chosen (Source_selection.resolve selection eliminator) in
      check "its equations come from the foundation's registrations"
        (Option.is_none selected.context && selected.equations <> []);
      let decode = Kernel.make_constant (Theory.signature theory) ("Data.Codec.BinaryWord.decode", []) in
      check "a library constant keeps its declaring theory"
        (match Source_selection.declaring selection decode with
         | Theory context -> Theory_name.to_string (Theory.name context) = "Data.Codec.BinaryWord"
         | Foundation | Unretained -> false));
  run "functional induction cannot admit a looping selected equation" (fun () ->
      let bundle = chosen (Equation_bundle.of_facts ~name:"loop" theory
          ~constant:"Data.Codec.BinaryWord.decode" ~facts:["WordClient.selected_loop"]) in
      let implementations = chosen (Equation_bundle.select [bundle]) in
      fails_reporting "the selected self-loop has no finite execution proof"
        "export.recursion.decrease"
        (fun () -> ignore (generate ~root:"Data.Codec.BinaryWord.decode" ~implementations "ocaml")));
  finish ()
