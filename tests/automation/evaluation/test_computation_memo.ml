(** Reuse only this invocation's checked closed evaluation results. *)
open Graded
open Kernel
open Syntax
open Check

module Fixture = Fixture.Make (struct let theories = ["Data.Boolean.Basic"] end)
let source = {|
theory ComputationMemo where
open import Data.Boolean.Basic

structure box = Box
  value : bool

def wrap : bool → bool where
  wrap p = p

def choose : α → bool where
  choose p = True

/// Two genuinely universal parameters exercise deferred rule derivation.
fun keep_first : box → bool → bool where
  keep_first (Box first) second = first

|} ^ "def transform : bool → bool where\n  transform p = " ^
  String.concat "" (List.init 64 (fun _ -> "notb (")) ^ "p" ^ String.make 64 ')' ^ "\n"
let theory = (success (check_document Fixture.theory source)).theory
let signature = Theory.signature theory
let parse = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory)
let environment control =
  let algebra = Theory.algebra theory ~control ~show:(fun _ -> "memo computation") in
  Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra
let frame = Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term
let control () = Search_control.start Search_control.default
let resources action = match action () with _ -> false | exception Search_control.Resource_limit _ -> true
let typed_input name ty =
  let variable = make_variable (name, ty) in
  let identity = make_abstraction (variable, variable) in
  let generic = parse "ComputationMemo.choose" in
  let expected = make_function_type (type_of identity, type_of (parse "True")) in
  let instance = instantiate (Syntax.type_match (type_of generic) expected []) generic in
  make_application (instance, identity)

let () =
  run "optional unchanged conversions never install reflexive memo rules" (fun () ->
    let evaluator = Computation.evaluator (environment (control ())) frame [] in
    let value = parse "True" in
    refused_with "the default evaluator still refuses an unchanged input"
      "compute: nothing here computes"
      (fun () -> Computation.evaluate evaluator value);
    let proof = Computation.evaluate ~allow_unchanged:true evaluator value in
    check "an explicitly allowed unchanged value has its exact closed reflexivity proof"
      (closed_constructive proof && alpha_equal (conclusion proof) (make_equation (value, value)));
    refused_with "reflexivity cannot be promoted to a nonterminating rewrite rule"
      "compute: the completed conversion is not a closed constant-headed computation rule"
      (fun () -> Computation.remember evaluator value);
    let computed = Computation.evaluate evaluator (parse "wrap True") in
    check "refused reflexivity promotion leaves ordinary evaluation usable"
      (alpha_equal (right_side (conclusion computed)) value);
    let original = environment (control ()) in
    let local = List.hd (Theory.fact theory (Ident.of_string "ComputationMemo.wrap.def")).theorems in
    let stronger = {original with Computation.definitions = (fun name ->
        if name = "ComputationMemo.wrap.def" then [Kernel.lift World.classical local] else [])} in
    let evaluator = Computation.evaluator stronger frame [] in
    check "unchanged mode retains stronger-grade diagnostics"
      (match Computation.evaluate ~allow_unchanged:true evaluator (parse "wrap True") with
       | _ -> false | exception Refusal.Refused {reason = message; _} -> contains message "grade above");
    let request = Search_control.start {Search_control.default with max_steps = 1} in
    check "unchanged mode does not suppress the caller's resource bound"
      (resources (fun () -> Computation.evaluate ~allow_unchanged:true
          (Computation.evaluator (environment request) frame []) (parse "wrap True"))));

  run "closed results are reused through record selectors" (fun () ->
    let direct = parse "transform True" and indirect = parse "transform (value (Box True))" in
    let measure promoted =
      let evaluator = Computation.evaluator (environment (control ())) frame [] in
      ignore (Computation.evaluate evaluator direct);
      if promoted then Computation.remember evaluator direct;
      let spent = ref 0 in
      let proof = Work_budget.with_limit ~steps:100_000 ~poll:(fun () -> incr spent)
          (fun () -> Computation.evaluate evaluator indirect) in
      check "the reused conversion has the exact original input and constructive result"
        (Kernel.alpha_equal (Syntax.left_side (conclusion proof)) indirect
         && Kernel.alpha_equal (Syntax.right_side (conclusion proof)) (parse "True")
         && grade proof = World.intuitionistic && Signature.admits signature proof);
      !spent in
    let ordinary = measure false and promoted = measure true in
    check "selector-written calls avoid re-expanding the checked function body" (promoted < ordinary));

  run "promotion accepts only completed closed conversions from this evaluator" (fun () ->
    let input = parse "wrap True" and other = parse "wrap False" in
    let evaluator = Computation.evaluator (environment (control ())) frame [] in
    refused_with "an uncomputed input supplies no cached authority"
      "compute: memo promotion needs a recent successful conversion of this exact input"
      (fun () -> Computation.remember evaluator input);
    ignore (Computation.evaluate evaluator input);
    Computation.remember evaluator input;
    Computation.remember evaluator input;
    refused_with "another input still requires its own checked conversion"
      "compute: memo promotion needs a recent successful conversion of this exact input"
      (fun () -> Computation.remember evaluator other);
    let other_evaluator = Computation.evaluator (environment (control ())) frame [] in
    refused_with "completed proofs cannot be borrowed from another evaluator"
      "compute: memo promotion needs a recent successful conversion of this exact input"
      (fun () -> Computation.remember other_evaluator input);
    let variable = make_variable ("contextual_input", type_of (parse "True")) in
    let input = make_application (parse "wrap", variable) in
    let contextual = Computation.evaluator (environment (control ())) {frame with ctx = [variable]} [] in
    ignore (Computation.evaluate contextual input);
    refused_with "a contextual result cannot become a closed pattern rule"
      "compute: a promoted conversion must be closed without hypotheses"
      (fun () -> Computation.remember contextual input);
    let opaque = Computation.evaluator ~opaque:[parse "True"] (environment (control ())) frame [] in
    ignore (Computation.evaluate opaque (parse "wrap True"));
    refused_with "cutpoints cannot be mistaken for fully evaluated payloads"
      "compute: memo promotion is unavailable with opaque cutpoints"
      (fun () -> Computation.remember opaque (parse "wrap True")));

  run "interrupted conversions can retry their deferred equations in the original frame" (fun () ->
    let equations = (Theory.fact theory (Ident.of_string "ComputationMemo.keep_first.simps")).theorems in
    let evaluator = Computation.evaluator (environment (control ())) frame equations in
    let input = parse "keep_first (Box True) False" in
    check "a caller interruption cannot become a cached equation"
      (match Work_budget.with_limit ~steps:1 ~poll:ignore (fun () -> Computation.evaluate evaluator input) with
       | _ -> false | exception Work_budget.Exhausted -> true);
    let faulted = Computation.evaluator (environment (control ())) frame equations in
    let marker = Invalid_argument "deferred equation callback fault" in
    check "a callback failure retains its identity across deferred conversion"
      (match Work_budget.with_limit ~steps:1 ~poll:(fun () -> raise marker)
          (fun () -> Computation.evaluate faulted input) with
       | _ -> false | exception error -> error == marker);
    let retried = Computation.evaluate faulted input in
    check "a failed callback leaves the original evaluator usable"
      (closed_constructive retried && alpha_equal (right_side (conclusion retried)) (parse "True"));
    let proof = Work_budget.with_limit ~steps:100_000 ~poll:ignore
        (fun () -> Computation.evaluate evaluator input) in
    check "the retry still derives the exact constructive conversion"
      (closed_constructive proof && Signature.admits signature proof
       && alpha_equal (left_side (conclusion proof)) input
       && alpha_equal (right_side (conclusion proof)) (parse "True")));

  run "promotion quotas and rewrite allowances cannot reset" (fun () ->
    let evaluator = Computation.evaluator (environment (control ())) frame [] in
    for index = 0 to 127 do
      let input = typed_input "identity" (make_type_variable ("memo_type_" ^ string_of_int index)) in
      ignore (Computation.evaluate evaluator input);
      Computation.remember evaluator input
    done;
    let input = typed_input "identity" (make_type_variable "memo_type_overflow") in
    ignore (Computation.evaluate evaluator input);
    check "a distinct 129th promotion refuses" (resources (fun () -> Computation.remember evaluator input));
    let first = typed_input "identity" (make_type_variable "memo_type_0") in
    Computation.remember evaluator first;
    let recent = Computation.evaluator (environment (control ())) frame [] in
    for index = 0 to 128 do
      ignore (Computation.evaluate recent (typed_input "identity" (make_type_variable ("recent_type_" ^ string_of_int index))))
    done;
    refused_with "completed promotion eligibility is bounded independently of normal-form memoization"
      "compute: memo promotion needs a recent successful conversion of this exact input"
      (fun () -> Computation.remember recent (typed_input "identity" (make_type_variable "recent_type_0")));
    Computation.remember recent (typed_input "identity" (make_type_variable "recent_type_128"));
    let limited = Computation.evaluator ~limit:1 (environment (control ())) frame [] in
    ignore (Computation.evaluate limited (parse "wrap True"));
    check "the next evaluation shares the original rewrite cap"
      (resources (fun () -> Computation.evaluate limited (parse "wrap False")));
    let ty = ref (make_type_variable "shared_type") in
    for _ = 1 to 16 do ty := make_function_type (!ty, !ty) done;
    let input = typed_input "identity" !ty in
    let evaluator = Computation.evaluator (environment (control ())) frame [] in
    ignore (Computation.evaluate evaluator input);
    check "expanded type sharing cannot bypass promotion syntax bounds" (resources (fun () -> Computation.remember evaluator input)));

  run "signature, grades and caller failures remain authoritative" (fun () ->
    let other = (success (check_document Fixture.theory
        (source ^ {|
/// A declaration absent from the receiving signature.
def foreign_only : bool → bool where foreign_only p = p
|}))).theory in
    let request = control () in
    let algebra = Theory.algebra other ~control:request ~show:(fun _ -> "foreign memo computation") in
    let foreign = Theory.computation other ~simplifier:(Theory.simplifier other ~control:request) algebra in
    let original = environment request in
    let foreign_lookup = {original with Computation.definitions = foreign.definitions} in
    let input = Parser.parse_term (Theory.syntax other) ~scope:(Theory.scope other) "wrap True" in
    let evaluator = Computation.evaluator foreign_lookup frame [] in
    refused_with "a fetched foreign source equation is refused before evaluation"
      "compute: a computation equation belongs to another signature"
      (fun () -> Computation.evaluate evaluator input);
    let local = List.hd (Theory.fact theory (Ident.of_string "ComputationMemo.wrap.def")).theorems in
    let foreign_constant = Parser.parse_term (Theory.syntax other) ~scope:(Theory.scope other) "foreign_only" in
    let hidden = Logic.right_conjunct (Logic.conj (Conversion.reflexive foreign_constant) local) in
    check "the hidden-dependency fixture has the same visible local statement"
      (alpha_equal (conclusion hidden) (conclusion local)
       && not (Signature.admits signature hidden));
    refused_with "an unused equation with erased foreign dependencies is refused at admission"
      "compute: a computation equation belongs to another signature"
      (fun () -> Computation.evaluator original frame [hidden]);
    let extra = make_variable ("unused_parameter", type_of (parse "True")) in
    let scoped = Conversion.weaken [extra] local in
    refused_with "an unused equation cannot carry context absent from its left side"
      "compute: the added fact memo computation is not a computation equation: a variable of it does not occur on its left side"
      (fun () -> Computation.evaluator original frame [scoped]);
    refused_with "an unused outer universal cannot introduce a parameter absent from the left side"
      "compute: the added fact memo computation is not a computation equation: a variable of it does not occur on its left side"
      (fun () -> Computation.evaluator original frame [Logic.generalise extra scoped]);
    let right_only = Conversion.sym (Logic.to_equals_truth (Conversion.reflexive extra)) in
    refused_with "an unused equation cannot introduce a right-only parameter"
      "compute: the added fact memo computation is not a computation equation: a variable of it does not occur on its left side"
      (fun () -> Computation.evaluator original frame [right_only]);
    let stopped = ref false in
    let cancelled = Search_control.start {Search_control.default with cancelled = (fun () -> !stopped)} in
    let cancelled_environment = environment cancelled in
    stopped := true;
    check "unused-equation admission retains cancellation"
      (match Computation.evaluator cancelled_environment frame [local] with
       | _ -> false | exception Search_control.Cancelled -> true);
    let faulty = ref false and marker = Failure "equation admission callback fault" in
    let request = Search_control.start {Search_control.default with
        cancelled = (fun () -> if !faulty then raise marker else false)} in
    let faulty_environment = environment request in
    faulty := true;
    check "unused-equation admission propagates the identical callback fault"
      (match Computation.evaluator faulty_environment frame [local] with
       | _ -> false | exception error -> error == marker);
    let exhausted = Search_control.start {Search_control.default with max_steps = 1} in
    check "unused-equation admission cannot replace the caller budget"
      (resources (fun () -> Computation.evaluator (environment exhausted) frame [local]));
    let fact = List.hd (Theory.fact theory (Ident.of_string "ComputationMemo.wrap.def")).theorems in
    refused_with "stronger equation evidence cannot enter an intuitionistic evaluator"
      "compute: the added fact memo computation is of a stronger grade than the goal's"
      (fun () -> Computation.evaluator original frame [lift World.classical fact]);
    let evaluator = Computation.evaluator original frame [] in
    let input = parse "wrap True" in
    ignore (Computation.evaluate evaluator input);
    let fault = Failure "memo promotion poll fault" in
    check "caller faults preserve their identity"
      (match Work_budget.with_limit ~steps:10 ~poll:(fun () -> raise fault)
          (fun () -> Computation.remember evaluator input) with
       | _ -> false | exception error -> error == fault);
    check "caller exhaustion cannot become a memo refusal"
      (match Work_budget.with_limit ~steps:1 ~poll:ignore
          (fun () -> Computation.remember evaluator input) with
       | _ -> false | exception Work_budget.Exhausted -> true);
    Computation.remember evaluator input;
    let cancelled = ref false in
    let request = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
    let evaluator = Computation.evaluator (environment request) frame [] in
    ignore (Computation.evaluate evaluator input);
    Computation.remember evaluator input;
    cancelled := true;
    check "even repeated promotion polls cancellation"
      (match Computation.remember evaluator input with
       | () -> false | exception Search_control.Cancelled -> true));
  finish ()
