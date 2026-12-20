(** Dependent call states need actual-result sequencing, never a guessed result.
    A tuple pattern of a call's result is sequenced alike, as is a case on a
    call's result whose branches call again, and a tuple pattern of a value
    that makes no call defines that value around the case on it, nested
    patterns included. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let source = {|theory SequentialClient where
open import Function.Basic
open import Language.Extraction.Recursion

/// A word with two distinguishable entries and no default inhabitant.
data bit = Low | High
data bits = Done | Push bit bits
data tree = Leaf bit | Node tree tree

/// Visit left before right, retaining every leaf in reverse traversal order.
fun gather : bits → tree → bits where
  gather acc (Leaf mark) = Push mark acc |
  gather acc (Node left right) =
    (let first = gather acc left in gather first right)

/// Explicit callback consumers; each operand is used in source order.
def apply_state : bits → (bits → bits) → bits where
  apply_state acc run = run acc
def both : bits → (bits → bits) → (bits → bits) → bits where
  both acc first second =
    (let acc = apply_state acc first in apply_state acc second)

/// Nested consumers use shadowed state names and two distinct closures.
fun gather_helpers : bits → tree → bits where
  gather_helpers acc (Leaf mark) = Push mark acc |
  gather_helpers acc (Node left right) =
    both acc (λacc. gather_helpers acc left) (λacc. gather_helpers acc right)

/// A recursive consumer has no finite callback schedule supplied by expansion.
fun recursive_consumer : bits → tree → (bits → bits) → bits where
  recursive_consumer acc (Leaf mark) run = run (Push mark acc) |
  recursive_consumer acc (Node left right) run = recursive_consumer acc left run

/// Passing self to that recursive helper must retain the original escape check.
fun recursive_callback : bits → tree → bits where
  recursive_callback acc (Leaf mark) = Push mark acc |
  recursive_callback acc (Node left right) =
    recursive_consumer acc left (λnext. recursive_callback next right)

/// A tuple pattern of a call's result binds both components before the
/// next call.
fun split_leaves : bits → bits → tree → bits × bits where
  split_leaves lows highs (Leaf Low) = (Push Low lows, highs) |
  split_leaves lows highs (Leaf High) = (lows, Push High highs) |
  split_leaves lows highs (Node left right) =
    (let (l, h) = split_leaves lows highs left in split_leaves l h right)

/// A tuple pattern of a value that makes no call binds the next call's
/// state.
fun swap_leaves : bits → bits → tree → bits × bits where
  swap_leaves first second (Leaf mark) = (Push mark first, second) |
  swap_leaves first second (Node left right) =
    (let (x, y) = (second, first) in swap_leaves x y left)

/// A nested tuple pattern of a call's result, its components used by the
/// next call in another order.
fun sort_leaves : bits → bits → bits → tree → bits × bits × bits where
  sort_leaves lows highs all (Leaf mark) = (lows, highs, Push mark all) |
  sort_leaves lows highs all (Node left right) =
    (let (l, h, a) = sort_leaves (Push Low lows) highs all left in
     sort_leaves l (Push High h) a right)

/// Whether a traversal stopped, or reached its end with a state.
data outcome = Halted | Reached bits

/// The low leaves, in reverse traversal order, until the first high leaf
/// halts the traversal: a case on a call's result, whose second branch
/// calls again from the state the first call reached.
fun gather_lows : bits → tree → outcome where
  gather_lows acc (Leaf Low) = Reached (Push Low acc) |
  gather_lows acc (Leaf High) = Halted |
  gather_lows acc (Node left right) =
    (case gather_lows acc left of
       Halted ⇒ Halted
     | Reached next ⇒ gather_lows next right)

/// An opaque consumer may invoke its callback arbitrarily: this is not a
/// finite source call schedule merely because its recursive input decreases.
fun escaping : ((bits → bits) → bits) → bits → tree → bits where
  escaping consume acc (Leaf mark) = Push mark acc |
  escaping consume acc (Node left right) = consume (λnext. escaping consume next left)
|}

let theory, contexts = Library_fixture.load_export
    (Foundation.create (Bootstrap.create ())) "SequentialClient" source

let select name = Plan.build ~registry:Backend.defaults
    ~profile:Compatibility.ocaml.id ~contexts theory ["SequentialClient." ^ name]

let program name =
  let plan = select name in
  Functional_program.build theory (Plan.functional_selection plan)

let definition (program : Functional_program.t) name =
  let item = List.find (fun (item : Functional_program.item) ->
      fst (Syntax.destruct_constant item.symbol.constant) = "SequentialClient." ^ name) program.items in
  match item.definition with
  | Some definition -> definition
  | None -> failwith (String.concat "\n" (List.map Problem.text item.problems))

let helper_program = lazy (program "gather_helpers")
let helpers (program : Functional_program.t) =
  List.filter_map (fun (item : Functional_program.item) ->
      Option.map (fun (definition : Functional_program.definition) ->
          {Functional_recursion.code = definition.code; equations = definition.symbol.equations}) item.definition)
      program.items

(* More unrelated source definitions than the callback-selection allowance.
   Both the selected inventory and its actual bodies are checked normally. *)
let large_inventory = lazy (
  let count = 1025 in
  let padding = List.init count (fun index ->
      Printf.sprintf "/// A separate identity unrelated to callback expansion.\ndef padding_%d : SequentialClient.bits → SequentialClient.bits where\n  padding_%d value = value\n\n" index index) in
  let rec balanced = function
    | [] -> "acc"
    | [value] -> value
    | values ->
        let middle = List.length values / 2 in
        let left = List.filteri (fun index _ -> index < middle) values
        and right = List.filteri (fun index _ -> index >= middle) values in
        "(join_state " ^ balanced left ^ " " ^ balanced right ^ ")" in
  let leaves = List.init count (fun index -> "(padding_" ^ string_of_int index ^ " acc)") in
  let source = source ^ "\n" ^ String.concat "" padding ^
    "/// A pure merge retains both computed operands in source order.\n" ^
    "def join_state : SequentialClient.bits → SequentialClient.bits → SequentialClient.bits where\n  join_state first second = first\n\n" ^
    "/// A balanced reachable dependency frontier is large despite shallow syntax.\n" ^
    "def wide : SequentialClient.bits → (SequentialClient.bits → SequentialClient.bits) → SequentialClient.bits where\n  wide acc run = run " ^ balanced leaves ^ "\n\n" ^
    "/// A real callback reaches the wide helper, unlike the unrelated identities.\n" ^
    "fun gather_wide : SequentialClient.bits → SequentialClient.tree → SequentialClient.bits where\n" ^
    "  gather_wide acc (SequentialClient.Leaf mark) = SequentialClient.Push mark acc |\n" ^
    "  gather_wide acc (SequentialClient.Node left right) = wide acc (λnext. gather_wide next left)\n" in
  let large_theory, large_contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "SequentialClient" source in
  let roots = ["SequentialClient.gather"; "SequentialClient.gather_helpers"; "SequentialClient.gather_wide"] @
      List.init count (fun index -> "SequentialClient.padding_" ^ string_of_int index) in
  let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id
      ~contexts:large_contexts large_theory roots in
  large_theory, Functional_program.build large_theory (Plan.functional_selection plan))

let generate () =
  let configuration = chosen (Profile.parse (Source.make ~uri:"memory:///sequential.toml" ~version:0 {|version = 1
theories = ["SequentialClient"]
roots = ["SequentialClient.gather", "SequentialClient.gather_helpers", "SequentialClient.both", "SequentialClient.split_leaves", "SequentialClient.swap_leaves", "SequentialClient.sort_leaves", "SequentialClient.gather_lows"]
[targets.native]
profile = "ocaml-5.5-v1"
|})) in
  let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts theory
      ["SequentialClient.gather"; "SequentialClient.gather_helpers"; "SequentialClient.both";
       "SequentialClient.split_leaves"; "SequentialClient.swap_leaves"; "SequentialClient.sort_leaves";
       "SequentialClient.gather_lows"] in
  let result = Generation.build ~registry:Backend.defaults
      ~target:(List.hd configuration.targets) theory plan in
  if not (Generation.successful result) then
    failwith (String.concat "\n" (List.map Problem.text result.problems));
  Option.get result.candidate

let () =
  run "dependent accumulator sequencing has exact constructive source evidence" (fun () ->
      let definition = definition (program "gather") "gather" in
      let receipt = chosen (Functional_recursion.certify
          ~equations:definition.symbol.equations theory definition.code) in
      check "every input has an actual finite evaluation"
        (closed_constructive (Functional_recursion.totality receipt));
      check "that evaluation agrees exactly with the selected source"
        (closed_constructive (Functional_recursion.correctness receipt));
      ignore (chosen (Functional_recursion.validate
          ~equations:definition.symbol.equations theory definition.code receipt)));
  run "patterns and cases of self calls' results have exact constructive source evidence" (fun () ->
      List.iter (fun name ->
          let definition = definition (program name) name in
          let receipt = chosen (Functional_recursion.certify
              ~equations:definition.symbol.equations theory definition.code) in
          check (name ^ " has an actual finite evaluation that agrees with the source")
            (closed_constructive (Functional_recursion.totality receipt)
             && closed_constructive (Functional_recursion.correctness receipt));
          ignore (chosen (Functional_recursion.validate
              ~equations:definition.symbol.equations theory definition.code receipt)))
        ["split_leaves"; "swap_leaves"; "sort_leaves"; "gather_lows"]);
  run "nested selected helpers preserve actual source evidence and selection identity" (fun () ->
      let program = Lazy.force helper_program in
      let definition = definition program "gather_helpers" in
      let selected = helpers program in
      let helpers = Functional_recursion.index_helpers ~control:(Search_control.start Search_control.default) selected in
      let receipt = chosen (Functional_recursion.certify ~helpers
          ~equations:definition.symbol.equations theory definition.code) in
      check "helper-dependent finite execution is closed and constructive"
        (closed_constructive (Functional_recursion.totality receipt)
         && closed_constructive (Functional_recursion.correctness receipt));
      ignore (chosen (Functional_recursion.validate ~helpers
          ~equations:definition.symbol.equations theory definition.code receipt));
      let helpers = List.map (fun (helper : Functional_recursion.helper) ->
          if fst (Syntax.destruct_constant helper.code.source) = "SequentialClient.both" then
            {helper with equations = Conversion.reflexive helper.code.source :: helper.equations}
          else helper) selected in
      let helpers = Functional_recursion.index_helpers ~control:(Search_control.start Search_control.default) helpers in
      check "another helper equation selection cannot reuse this receipt"
        (match Functional_recursion.validate ~helpers
            ~equations:definition.symbol.equations theory definition.code receipt with
         | Ok _ -> false
         | Error problems -> List.exists (fun problem ->
             problem.Problem.code = Problem.RecursionBinding) problems));
  run "callback expansion retains caller cancellation, budgets and unambiguous selections" (fun () ->
      let program = Lazy.force helper_program in
      let definition = definition program "gather_helpers" in
      let helpers = List.map (fun (helper : Functional_recursion.helper) -> helper.code) (helpers program) in
      let expand control helpers =
        let helpers = Functional_ir.index_helpers ~control helpers in
        Functional_ir.expand_callbacks ~control ~callee:definition.code.source ~helpers definition.code in
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      cancelled := true;
      check "cancellation propagates from the first expansion step"
        (try ignore (expand control helpers); false with Search_control.Cancelled -> true);
      let marker = Failure "foreign helper index callback fault" in
      let faulty = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> if !faulty then raise marker else false)} in
      faulty := true;
      check "header indexing preserves a foreign caller fault"
        (match expand control helpers with _ -> false | exception raised -> raised == marker);
      let control = Search_control.start {Search_control.default with max_steps = 2} in
      check "expansion does not replace the caller's allowance"
        (try ignore (expand control helpers); false with Search_control.Resource_limit _ -> true);
      let rejected expected helpers = match expand (Search_control.start Search_control.default) helpers with
        | Ok _ -> false
        | Error problems -> List.exists (fun problem -> problem.Problem.code = expected) problems in
      check "duplicate helper selections are not resolved by list order"
        (rejected Problem.RecursionExpansionSelection (List.hd helpers :: helpers));
      check "many copies of an actually used helper remain ambiguous"
        (rejected Problem.RecursionExpansionSelection (List.init 1025 (fun _ -> List.hd helpers) @ helpers));
      ignore (chosen (expand (Search_control.start Search_control.default) helpers)));
  run "unrelated inventories do not consume the actual callback-selection allowance" (fun () ->
      let large_theory, program = Lazy.force large_inventory in
      let inventory = helpers program in
      check "the checked source inventory exceeds the former blanket cutoff"
        (List.length inventory > 1024);
      let control = Search_control.start Search_control.default in
      let selected = Functional_recursion.index_helpers ~control inventory in
      let plain = definition program "gather" and callbacks = definition program "gather_helpers" in
      List.iter (fun (definition : Functional_program.definition) ->
          let receipt = chosen (Functional_recursion.certify ~control ~helpers:selected
              ~equations:definition.symbol.equations large_theory definition.code) in
          ignore (chosen (Functional_recursion.validate ~control ~helpers:selected
              ~equations:definition.symbol.equations large_theory definition.code receipt))) [plain; callbacks];
      let wide = List.find_map (fun (item : Functional_program.item) ->
          if fst (Syntax.destruct_constant item.symbol.constant) = "SequentialClient.gather_wide" then item.definition else None)
          program.items |> Option.get in
      let codes = Functional_ir.index_helpers ~control (List.map (fun (helper : Functional_recursion.helper) -> helper.code) inventory) in
      check "the unchanged limit still bounds actual reachable helper selections"
        (match Functional_ir.expand_callbacks ~control ~callee:wide.code.source ~helpers:codes wide.code with
         | Ok _ -> false
         | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.RecursionExpansionLimit) problems));
  run "a recursive selected consumer cannot hide self calls" (fun () ->
      let program = program "recursive_callback" in
      let definition = definition program "recursive_callback" in
      let control = Search_control.start Search_control.default in
      let selected = Functional_recursion.index_helpers ~control (helpers program) in
      check "a recursive helper is not treated as a finite callback schedule"
        (match Functional_recursion.certify ~control ~helpers:selected
            ~equations:definition.symbol.equations theory definition.code with
         | Ok _ -> false
         | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.RecursionEscape) problems));
  run "native sequencing preserves order, multiplicity and the incoming state" (fun () ->
      Native_client.ocaml ~client:{|let () =
  assert (gather Done (Leaf Low) = Push (Low, Done));
  assert (gather (Push (High, Done)) (Node (Leaf Low, Leaf High)) =
    Push (High, Push (Low, Push (High, Done))));
  let same = Leaf Low in
  assert (gather Done (Node (same, same)) = Push (Low, Push (Low, Done)));
  assert (gather Done (Node (Leaf Low, Node (Leaf Low, Leaf High))) =
    Push (High, Push (Low, Push (Low, Done))));
  let calls = ref [] in
  let mark bit value = calls := !calls @ [bit]; Push (bit, value) in
  assert (both Done (mark Low) (mark High) = Push (High, Push (Low, Done)));
  assert (!calls = [Low; High]);
  assert (gather_helpers Done (Node (Leaf Low, Node (Leaf Low, Leaf High))) =
    Push (High, Push (Low, Push (Low, Done))));
  assert (gather_helpers (Push (High, Done)) (Node (same, same)) =
    Push (Low, Push (Low, Push (High, Done))));
  assert (split_leaves Done Done (Node (Leaf Low, Node (Leaf High, Leaf Low))) =
    Pair (Push (Low, Push (Low, Done)), Push (High, Done)));
  assert (swap_leaves Done (Push (High, Done)) (Node (Leaf Low, Leaf High)) =
    Pair (Push (Low, Push (High, Done)), Done));
  assert (sort_leaves Done Done Done (Node (Leaf Low, Leaf High)) =
    Pair (Push (Low, Done), Pair (Push (High, Done), Push (High, Push (Low, Done)))));
  assert (gather_lows Done (Node (Leaf Low, Leaf Low)) = Reached (Push (Low, Push (Low, Done))));
  assert (gather_lows Done (Node (Leaf High, Leaf Low)) = Halted);
  assert (gather_lows (Push (High, Done)) (Node (Leaf Low, Node (Leaf Low, Leaf High))) = Halted)
|} (generate ()));
  run "a recursive callback passed to an opaque consumer still escapes" (fun () ->
      let definition = definition (program "escaping") "escaping" in
      check "actual-result sequencing does not admit an arbitrary callback"
        (match Functional_recursion.certify
            ~equations:definition.symbol.equations theory definition.code with
         | Ok _ -> false
         | Error problems -> List.exists (fun problem ->
             problem.Problem.code = Problem.RecursionEscape) problems));
  finish ()
