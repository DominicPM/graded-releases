(** Exact source calls remain distinct from backend capability requests. *)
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
        ~description:"functional source operation selection" ~program:Sys.executable_name
        ~arguments:["--bounded-child"] () in
    print_string result.output;
    exit (match result.status with Unix.WEXITED code -> code | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> 1)
  end
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let loaded = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "FunctionalOperation" {|theory FunctionalOperation where
import Arithmetic.Natural.Addition
open import Data.Word.Ring
open import Data.Word.Type
open import Language.Extraction.Mappings.UnsignedWord
open import Language.Extraction.NaturalEvaluation
open import Sets.Finite.Dimension
def ordinary : word 32 → word 32 → word 32 where ordinary left right = left
|}
let theory = loaded.theory
let contexts = List.map snd loaded.dependencies
let signature = Theory.signature theory
let entry = Word_views.instance (Word_views.library_view loaded) 32
let binary = make_function_type (entry.source_type, make_function_type (entry.source_type, entry.source_type))
let dimension = match snd (strip_applications entry.decode) with [dimension] -> dimension | _ -> assert false
let head = make_constant_at_type signature
    ("Data.Word.Ring.plus_word.add", make_function_type (type_of dimension, binary))
let source = make_application (head, dimension)
let receipt = chosen (U.create ~contexts theory ~entry source)
let mappings backend = chosen (Mapping.make_entries [Mapping_unsigned.pack entry
    (R.target entry ~backend:backend)])
let selected = chosen (F.select ~contexts theory ~mappings:(mappings "rust") [receipt])
let left = make_variable ("left", entry.source_type) and right = make_variable ("right", entry.source_type)
let code expected = function Error problems -> List.exists (fun (problem : Problem.t) -> problem.code = expected) problems | Ok _ -> false
let () =
  run "empty selections do not share validation state" (fun () ->
      let first = F.empty () and second = F.empty () in
      check "fresh independent selections" (not (F.same_selection first second));
      check "each empty selection validates"
        (Result.is_ok (F.validate ~contexts theory ~mappings:Mapping.empty first)
         && Result.is_ok (F.validate ~contexts theory ~mappings:Mapping.empty second)));
  run "discarding an empty selection releases its validation inputs" (fun () ->
      let weak = Weak.create 1 in
      let validate_temporary () =
        let bootstrap = Bootstrap.create () in
        let temporary = Theory.create ~datatype:bootstrap.datatype
            ~type_class:bootstrap.type_class ~tuple:bootstrap.tuple bootstrap.state
            ~name:(Theory_name.of_string "TemporaryOperationSelection") in
        Weak.set weak 0 (Some temporary);
        check "temporary context validates" (Result.is_ok (F.validate temporary ~mappings:Mapping.empty (F.empty ()))) in
      validate_temporary ();
      Gc.full_major ();
      Gc.full_major ();
      check "no global selection retains the temporary context" (not (Weak.check weak 0)));
  run "deep presentations are charged before type instantiation" (fun () ->
      let signature = Theory.signature theory in
      let symbol = constant_symbol signature "FunctionalOperation.ordinary" in
      let entry = Option.get (Code_registry.find (Theory.environment theory).code symbol) in
      let clause = List.hd entry.presentation.clauses in
      let ty = type_of clause.body in
      let f = make_variable ("deep_f", make_function_type (ty, ty)) in
      let body = List.fold_left (fun body _ -> make_application (f, body)) clause.body (List.init 5000 Fun.id) in
      let presentation = {entry.presentation with clauses = [{clause with body}]} in
      (* Every one of the 5000 nested nodes is charged, so a budget below
         that is exhausted before any recursive mapping of the term. *)
      let exhausted presentation =
        let control = Search_control.start {Search_control.default with max_steps = 5000} in
        try ignore (Functional_lower.compile ~control ~presentation ~equations:[entry.equations] theory entry.constant); false
        with Search_control.Resource_limit _ -> true in
      check "deep term exhausts a small request budget before recursive mapping" (exhausted presentation);
      let pattern = List.fold_left (fun pattern _ -> Match_spec.When (pattern, truth_term))
          (List.hd clause.arguments) (List.init 5000 Fun.id) in
      let presentation = {entry.presentation with clauses = [{clause with arguments = [pattern]}]} in
      check "deep pattern exhausts a small request budget before recursive mapping" (exhausted presentation));
  run "maximal actual source call retains exact arguments and evidence" (fun () ->
      let call = chosen (F.match_call selected (make_applications (source, [left; right]))) |> Option.get in
      let first, second = match F.operands call with [first; second] -> first, second | _ -> assert false in
      check "actual operand order retained" (term_equal first left && term_equal second right);
      check "same receipt and exact specialized source retained"
        (Option.fold ~none:false ~some:(fun found -> found == receipt) (F.addition (F.operation call)) && term_equal (F.source (F.operation call)) source);
      check "original source evidence remains accessible"
        (List.for_all2 (fun first second -> alpha_equal (conclusion first) (conclusion second))
          (F.evidence (F.operation call)) (U.evidence receipt));
      let swapped = chosen (F.match_call selected (make_applications (source, [right; left]))) |> Option.get in
      let first, second = match F.operands swapped with [first; second] -> first, second | _ -> assert false in
      check "swapping actual syntax does not swap its interpretation" (term_equal first right && term_equal second left));
  run "selected malformed calls refuse rather than changing ordinary calls" (fun () ->
      check "unapplied registered-prefix operation is not a binary call"
        (code Problem.FunctionalOperationArity (F.match_call selected source));
      check "partial selected call refused precisely"
        (code Problem.FunctionalOperationArity (F.match_call selected (make_application (source, left))));
      check "missing dictionary prefix refused precisely"
        (code Problem.FunctionalOperationPrefix (F.match_call selected head));
      let dictionary = make_variable ("dictionary", type_of dimension) in
      let dictionary_alias = make_application (make_abstraction (dictionary, dictionary), dimension) in
      check "beta-equivalent dictionary is not the admitted prefix"
        (code Problem.FunctionalOperationPrefix
          (F.match_call selected (make_applications (head, [dictionary_alias; left; right]))));
      let ordinary = make_constant signature ("FunctionalOperation.ordinary", []) in
      check "ordinary matching-signature call unchanged"
        (chosen (F.match_call selected (make_applications (ordinary, [left; right]))) = None));
  run "source selections revalidate independently of backend spelling" (fun () ->
      check "same source package validates with another backend request"
        (Result.is_ok (F.validate ~contexts theory ~mappings:(mappings "ocaml") selected));
      check "duplicate exact operation refused"
        (code Problem.FunctionalOperationDuplicate
          (F.select ~contexts theory ~mappings:(mappings "rust") [receipt;receipt]));
      check "missing actual source view refused"
        (code Problem.FunctionalOperationView (F.validate ~contexts theory ~mappings:Mapping.empty selected));
      check "changed world refused"
        (Result.is_error (F.validate ~world:World.classical ~contexts theory ~mappings:(mappings "rust") selected));
      let original = U.source receipt in
      let entry = chosen (Equation_bundle.entry signature ~constant:original.constant
          ~equations:[Conversion.reflexive original.constant] ~origin:original.origin) in
      let implementations = chosen (Equation_bundle.select
          [chosen (Equation_bundle.make ~name:"changed-functional-operation" [entry])]) in
      check "changed original choice refused" (Result.is_error
        (F.validate ~implementations ~contexts theory ~mappings:(mappings "rust") selected)));
  run "selection and matching share caller resource controls" (fun () ->
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      Search_control.step control;
      check "matching does not reset allowance" (try
          ignore (F.match_call ~control selected (make_applications (source, [left; right]))); false
        with Search_control.Resource_limit _ -> true);
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      cancelled := true;
      check "selection cancellation propagates" (try
          ignore (F.validate ~control ~contexts theory ~mappings:(mappings "rust") selected); false
        with Search_control.Cancelled -> true));
  finish ()
