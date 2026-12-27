(** Checked observations read persistent array expressions without building them. *)
open Graded
open Kernel
open Check

let imports = ["Arithmetic.Natural.Addition"; "Arithmetic.Natural.Algebra";
  "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Comparison"; "Arithmetic.Natural.Decision";
  "Data.Array.Basic"; "Data.Boolean.Basic";
  "Data.List.Basic"; "Data.Maybe.Basic"; "Data.Nat.Equality";
  "Foundations.DecidableEquality"; "Function.Basic"; "Order.Linear"]
module Fixture = Fixture.Make (struct let theories = imports end)
let theory = (success (check_document Fixture.theory {|
theory ArrayObservations where
import Data.Array.Basic as Array
open Arithmetic.Natural.Basic
open Data.Boolean.Basic
open Data.Maybe.Basic
open Function.Basic

/// A local constructor gives the metadata test its own nominal declaration.
data marker = Marker

/// An ordinary visible helper exposes its persistent-array operation.
def wrapped_make : ℕ → α → Array.array α where
  wrapped_make n value = Array.make n value

/// A visible helper can expose an indexed write too.
def wrapped_set : Array.array α → ℕ → α → Array.array α where
  wrapped_set a i value = Array.set a i value

/// The untaken branch deliberately contains an opaque payload operation.
def selected_make : bool → ℕ → α → Array.array α where
  selected_make flag n value =
    if flag then identity (Array.make n value) else Array.make n value

/// A visible operation in a higher-priority observer need not match fully.
def wrapped_flag : bool → bool where
  wrapped_flag flag = flag

/// The data argument is not needed in either selected Boolean case.
fun choose_flag : bool → α → bool where
  choose_flag True ignored = True |
  choose_flag False ignored = False

/// An observer with a narrower argument than the ordinary constructor cases.
lemma choose_wrapped_false:
  shows choose_flag (wrapped_flag False) ignored = False
by (simp add: wrapped_flag.def)
|})).theory
let signature = Theory.signature theory
let parse = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory)
let fact name = (Theory.fact theory (Ident.of_string name)).theorems
let observations = List.concat_map fact
    ["Data.Array.Basic.get_set"; "Data.Array.Basic.get_push"; "Data.Array.Basic.get_make_eq";
     "Data.Array.Basic.length_set"; "Data.Array.Basic.length_push"; "Data.Array.Basic.length_make"]
exception Materialised of string
exception Payload_inspected
let environment control =
  let algebra = Theory.algebra theory ~control ~show:(fun _ -> "array observation") in
  let env = Theory.computation theory ~simplifier:Simp.basic_ss algebra in
  {env with Computation.definitions = (fun name ->
       if name = "Function.Basic.identity.def" || name = "Function.Basic.identity.simps" then raise Payload_inspected;
       env.definitions name)}
let frame input = Tactics.{ctx = free_variables input; asl = []; ambient = [];
  w = Syntax.make_equation (input, input); bound = World.intuitionistic}
let payload = parse "identity ((p:prop) ∧ ⊤)"
let check_conversion ?(facts = observations) ?(forbid = []) input expected =
  let input = parse input and expected = parse expected in
  let control = Search_control.start Search_control.default in
  let env = environment control in
  let env = {env with Computation.definitions = (fun name ->
      if List.exists (fun prefix -> name = prefix ^ ".def" || name = prefix ^ ".simps") forbid then raise (Materialised name);
      env.definitions name)} in
  let proof = Computation.compute_conversion ~limit:100 ~opaque:[payload] env (frame input) facts input in
  check "the exact observation is certified without touching its payload"
    (Kernel.alpha_equal (Syntax.left_side (conclusion proof)) input
     && Kernel.alpha_equal (Syntax.right_side (conclusion proof)) expected
     && grade proof = World.intuitionistic && hypotheses proof = []
     && Signature.admits signature proof);
  proof

let () =
  run "ordinary constructor matching avoids observer search work" (fun () ->
      let input = parse "Data.List.Basic.length (Data.List.Basic.replicate 24 True)" in
      let expected = parse "(24:ℕ)" in
      let measure known =
        let control = Search_control.start Search_control.default in
        let env = environment control in
        let env = if known then env else {env with Computation.constructor = (fun _ -> false)} in
        let work = ref 0 in
        let proof = Work_budget.with_limit ~steps:500_000 ~poll:(fun () -> incr work)
            (fun () -> Computation.compute_conversion env (frame input) [] input) in
        check "constructor metadata changes strategy, never the certified answer"
          (Kernel.alpha_equal (Syntax.left_side (conclusion proof)) input
           && Kernel.alpha_equal (Syntax.right_side (conclusion proof)) expected
           && grade proof = World.intuitionistic && hypotheses proof = []
           && Signature.admits signature proof);
        !work in
      ignore (measure true);
      let ordinary = measure true and conservative = measure false in
      Check.measure "constructor matching work: known=%d unknown=%d" ordinary conservative;
      check "known constructor patterns do not pay for intermediate observer searches"
        (ordinary < conservative));
  run "numeric consumers share only their invocation's admitted arithmetic state" (fun () ->
      let control = Search_control.start Search_control.default in
      let env = environment control in
      let resolves = ref 0 in
      let env = {env with Computation.algebra = {env.algebra with resolve = (fun ~scope ty ->
          incr resolves; env.algebra.resolve ~scope ty)}} in
      let input = parse "(2:ℕ) + 3" in
      let evaluator = Computation.evaluator env (frame input) [] in
      ignore (Computation.evaluate evaluator input);
      let initialized = !resolves in
      let numeric = Option.get (Computation.numerals evaluator) in
      check "the accessor does not rebuild or resolve an already initialized carrier"
        (!resolves = initialized && Option.get (Computation.numerals evaluator) == numeric);
      let proof = Option.get (Evaluation.numeral_value numeric input) in
      check "the same frame still produces admitted constructive evidence"
        (grade proof = World.intuitionistic && hypotheses proof = []
         && context proof = [] && Signature.admits signature proof
         && Kernel.alpha_equal (Syntax.left_side (conclusion proof)) input
         && Evaluation.natural_machine_value numeric (Syntax.right_side (conclusion proof)) = Some 5);
      let other = Computation.evaluator env (frame input) [] in
      check "separate evaluator frames own separate arithmetic states"
        (Option.get (Computation.numerals other) != numeric);
      let zero, dictionaries = Syntax.strip_applications (parse "(0:ℕ)") in
      let dictionary = List.hd dictionaries in
      let outside = make_variable ("outside_numeric_scope", type_of dictionary) in
      check "a state cannot acquire another frame's dictionary through literal decoding"
        (Evaluation.natural_machine_value numeric (make_application (zero, outside)) = None);
      let stronger = lift World.classical (List.hd (fact "ArrayObservations.wrapped_make.def")) in
      check "exposing the numeric state cannot bypass equation-grade admission"
        (match Computation.evaluator env (frame input) [stronger] with
         | _ -> false | exception Refusal.Refused {reason = message; _} -> contains message "stronger grade"));
  run "numeric state access keeps original cancellation and callback failures" (fun () ->
      let cancel = ref false and fault = ref None in
      let control = Search_control.start {Search_control.default with cancelled = (fun () ->
          match !fault with Some error -> raise error | None -> !cancel)} in
      let env = environment control in
      let input = parse "(2:ℕ) + 3" in
      let evaluator = Computation.evaluator env (frame input) [] in
      cancel := true;
      check "a cached state never hides cancellation"
        (match Computation.numerals evaluator with _ -> false | exception Search_control.Cancelled -> true);
      cancel := false;
      let error = Failure "numeric accessor callback fault" in
      fault := Some error;
      check "a caller fault retains its exact identity"
        (match Computation.numerals evaluator with _ -> false | exception raised -> raised == error));
  run "normal-form and logical-tidy attribution preserves proof and charged work" (fun () ->
      let input = parse "wrapped_make 24 (Data.List.Basic.replicate 12 True)" in
      let action () =
        let control = Search_control.start Search_control.default in
        let env = environment control and work = ref 0 in
        let proof = Work_budget.with_limit ~steps:500_000
            ~poll:(fun () -> incr work; Proof_trace.work 1)
            (fun () -> Computation.compute_conversion env (frame input) [] input) in
        proof, !work in
      ignore (action ());
      let original, untraced = action () in
      let result, report = Proof_trace.record ~level:Proof_trace.Spans ~max_nodes:32
          Proof_trace.Engine "data conversion attribution" action in
      let traced_proof, traced = match result with Ok result -> result | Error (error, _) -> raise error in
      let rec find label span =
        if span.Proof_trace.label = label then Some span
        else List.find_map (find label) span.children in
      let rec work span = span.Proof_trace.work + List.fold_left (fun total child -> total + work child) 0 span.children in
      let normal = Option.get (find "compute normal form" report.root)
      and tidy = Option.get (find "compute logical tidy" report.root) in
      Check.measure "data conversion work: total=%d normal=%d tidy=%d" traced (work normal) (work tidy);
      check "diagnostic spans do not alter caller charges or the checked equation"
        (untraced = traced && Kernel.alpha_equal (conclusion original) (conclusion traced_proof)
         && grade traced_proof = World.intuitionistic && hypotheses traced_proof = []
         && Signature.admits signature traced_proof);
      check "both phases attribute work without inspecting data payloads"
        (work normal > 0 && work tidy > 0));
  run "a computation that reaches truth needs no logical tidy" (fun () ->
      let input = parse "(2:ℕ) + 3 = 5" in
      let control = Search_control.start Search_control.default in
      let result, report = Proof_trace.record ~level:Proof_trace.Spans ~max_nodes:32
          Proof_trace.Engine "closed decision" (fun () ->
              Computation.compute_conversion (environment control) (frame input) [] input) in
      let proof = match result with Ok proof -> proof | Error (error, _) -> raise error in
      check "the kernel admits the original proposition's conversion to truth"
        (Signature.admits signature proof
         && Kernel.alpha_equal (Syntax.left_side (conclusion proof)) input
         && Kernel.alpha_equal (Syntax.right_side (conclusion proof)) Syntax.truth_term);
      check "normalisation runs without the logical simplifier"
        (List.exists (fun phase -> phase.Proof_trace.label = "compute normal form") report.root.children
         && not (List.exists (fun phase -> phase.Proof_trace.label = "compute logical tidy") report.root.children)));
  run "the work charged depends neither on the caches nor on collection" (fun () ->
      (* The budget decides whether a proof succeeds, so what a computation
         is charged must not depend on what the caches it consults hold,
         whether an earlier computation filled them or a collection has
         emptied them. The first run meets this term and its environment
         afresh; every later one, after a full collection, finds them. *)
      let input = parse "wrapped_make 24 (Data.List.Basic.replicate 12 False)" in
      let charged () =
        let work = ref 0 in
        ignore (Work_budget.with_limit ~steps:500_000 ~poll:(fun () -> incr work) (fun () ->
            let control = Search_control.start Search_control.default in
            Computation.compute_conversion (environment control) (frame input) [] input));
        !work in
      let first = charged () in
      let later = List.init 50 (fun _ -> Gc.full_major (); charged ()) in
      let differing = List.filter (fun work -> work <> first) later in
      check (Printf.sprintf "every run is charged the %d units of the first, %d of 50 not: %s" first
               (List.length differing) (String.concat ", " (List.map string_of_int differing)))
        (differing = []));
  run "constructor metadata checks actual declaration identity" (fun () ->
      let control = Search_control.start Search_control.default in
      let env = environment control in
      let other = (success (check_document Fixture.theory
          "theory ArrayObservations where\n/// An independent declaration with the same name.\ndata marker = Marker\n")).theory in
      let other_parse = Parser.parse_term (Theory.syntax other) ~scope:(Theory.scope other) in
      let symbol = function Constant (constant, _) -> constant | _ -> assert false in
      let own = symbol (parse "Marker") and foreign = symbol (other_parse "Marker") in
      check "the same spelling cannot borrow another theory's constructor classification"
        (own.name = foreign.name && not (symbol_equal own foreign)
         && env.constructor own && not (env.constructor foreign)));
  run "constructor metadata callbacks preserve foreign failures" (fun () ->
      let control = Search_control.start Search_control.default in
      let env = environment control in
      let fault = Failure "constructor registry callback fault" in
      let env = {env with Computation.constructor = (fun _ -> raise fault)} in
      let input = parse "Data.List.Basic.length (Data.List.Basic.Cons True Data.List.Basic.Nil)" in
      check "a registry failure is not mistaken for an unsupported equation"
        (match Computation.protect_callbacks env (fun guarded ->
             Computation.compute_conversion guarded (frame input) [] input) with
         | _ -> false | exception error -> error == fault));
  run "total array observations preserve all index boundaries" (fun () ->
      List.iter (fun (input, expected) -> ignore (check_conversion input expected))
        ["Array.get (Array.set (Array.make 1000000 (identity ((p:prop) ∧ ⊤))) 7 (q:prop)) 7", "Just (q:prop)";
         "Array.get (Array.set (Array.make 1000000 (identity ((p:prop) ∧ ⊤))) 7 (q:prop)) 9", "Just (identity ((p:prop) ∧ ⊤))";
         "Array.get (Array.set (Array.make 0 (identity ((p:prop) ∧ ⊤))) 0 (q:prop)) 0", "(Nothing:maybe prop)";
         "Array.get (Array.push (Array.make 2 (identity ((p:prop) ∧ ⊤))) (q:prop)) 2", "Just (q:prop)";
         "Array.get (Array.push (Array.make 2 (identity ((p:prop) ∧ ⊤))) (q:prop)) 3", "(Nothing:maybe prop)";
         "Array.get (Array.push (Array.make 2 (identity ((p:prop) ∧ ⊤))) (q:prop)) 1", "Just (identity ((p:prop) ∧ ⊤))"]);
  run "a visible helper exposes its requested observer head before unfolding it" (fun () ->
      ignore (check_conversion ~facts:(fact "Data.Array.Basic.get_make_eq")
        ~forbid:["Data.Array.Basic.make"]
        "Array.get (wrapped_make 1000000 (identity ((p:prop) ∧ ⊤))) 0"
        "Just (identity ((p:prop) ∧ ⊤))");
      ignore (check_conversion ~forbid:["Data.Array.Basic.set"; "Data.Array.Basic.make"]
        "Array.get (wrapped_set (Array.make 1000000 (identity ((p:prop) ∧ ⊤))) 7 (q:prop)) 7"
        "Just (q:prop)");
      ignore (check_conversion ~forbid:["Data.Array.Basic.make"]
        "Array.get (selected_make False 1000000 (identity ((p:prop) ∧ ⊤))) 0"
        "Just (identity ((p:prop) ∧ ⊤))"));
  run "observer heads do not stop unrelated array consumers" (fun () ->
      ignore (check_conversion
        "Array.fold (λstate item. state) True (wrapped_make 2 False)" "True"));
  run "failed observer patterns retain lazy ordinary constructor matching" (fun () ->
      ignore (check_conversion ~facts:(fact "ArrayObservations.choose_wrapped_false")
        "choose_flag (wrapped_flag True) (identity ((q:prop) ∧ ⊤))" "True"));
  run "completed normal forms and shortcuts cannot hide an observer head" (fun () ->
      List.iter (fun promote ->
        let control = Search_control.start Search_control.default in
        let env = environment control in
        let env = {env with Computation.definitions = (fun name ->
            if String.starts_with ~prefix:"Data.List.Basic.nth" name then raise (Materialised name);
            env.definitions name)} in
        let evaluator = Computation.evaluator env (Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term)
            (fact "Data.Array.Basic.get_make_eq") in
        let earlier = parse "wrapped_make 2 True" in
        ignore (Computation.evaluate evaluator earlier);
        if promote then Computation.remember evaluator earlier;
        let input = parse "Array.get (wrapped_make 2 True) 0" in
        let proof = Computation.evaluate evaluator input in
        check "the observed result uses the checked head equation rather than list materialization"
          (Kernel.alpha_equal (Syntax.left_side (conclusion proof)) input
           && Kernel.alpha_equal (Syntax.right_side (conclusion proof)) (parse "Just True")
           && grade proof = World.intuitionistic && hypotheses proof = []
           && Signature.admits signature proof)) [false; true]);
  run "a computation of many steps needs no more stack than one of a few" (fun () ->
      (* Each step of [down] leaves a call on a binary numeral, a term as
         shallow as the first: the reduction is twenty thousand steps long,
         and with the stack a hundred and twenty-eight thousand words deep,
         a frame of the host's for each step would exhaust it. *)
      let counting = (success (check_document Fixture.theory {|
theory Counting where
open Arithmetic.Natural.Basic

/// Count [n] down to zero.
fun down : ℕ → ℕ where
  down Zero = Zero |
  down (Suc n) = down n
|})).theory in
      let parse = Parser.parse_term (Theory.syntax counting) ~scope:(Theory.scope counting) in
      let input = parse "Counting.down 20000" and expected = parse "(0:ℕ)" in
      let control = Search_control.start Search_control.default in
      let algebra = Theory.algebra counting ~control ~show:(fun _ -> "count") in
      let env = Theory.computation counting ~simplifier:(Theory.simplifier counting ~control) algebra in
      let settings = Gc.get () in
      let proof = Fun.protect ~finally:(fun () -> Gc.set settings) (fun () ->
          Gc.set {settings with stack_limit = 1 lsl 17};
          Computation.compute_conversion env (frame input) [] input) in
      check "the count is computed within the stack"
        (Kernel.alpha_equal (Syntax.left_side (conclusion proof)) input
         && Kernel.alpha_equal (Syntax.right_side (conclusion proof)) expected
         && hypotheses proof = []));
  finish ()
