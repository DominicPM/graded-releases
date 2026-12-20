(** The sat method's word route, for word equations and zero observations, through the actual
    checked word profile; and the smt route's Skolem witnesses over words, whose matrix need not
    be stable. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Arithmetic.Natural.Addition"; "Data.Boolean.Basic"; "Data.Word.Bitwise"; "Data.Word.Order";
     "Data.Word.Ring"; "Data.Word.Shift"; "Data.Word.Signed"; "Data.Word.Type"; "Foundations.DecidableEquality";
     "Function.Basic"; "Logic.SMT.BitVector.Compilation.Counterexamples"; "Logic.SMT.BitVector.Theory.Reflection";
     "Order.Linear"; "Sets.Finite.Dimension"] end)

let theory = Fixture.theory
let scope = List.fold_left (fun scope name -> Namespace.open_namespace (Ident.of_string name) scope)
    (Theory.scope theory) ["Data.Word.Bitwise"; "Data.Word.Order"; "Data.Word.Ring"; "Data.Word.Type";
      "Foundations.DecidableEquality"; "Sets.Finite.Dimension"]
let parse = Parser.parse_term (Theory.syntax theory) ~scope
let goal text =
  let w = parse text in
  Tactics.{ctx = Kernel.free_variables w; asl = []; ambient = []; w; bound = World.intuitionistic}
let environment control =
  let algebra = Theory.algebra theory ~control
      ~show:(Printer.string_of_term (Printer.options (Theory.syntax theory))) in
  Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra
let rec entered label span =
  span.Proof_trace.label = label || List.exists (entered label) span.children
let rec count label span =
  (if span.Proof_trace.label = label then 1 else 0) +
    List.fold_left (fun total child -> total + count label child) 0 span.children
let recorded ?(work = 1_000_000) label action =
  let result, report = Proof_trace.record ~level:Proof_trace.Spans ~max_nodes:512
      Proof_trace.Engine label (fun () ->
        Work_budget.with_limit ~steps:work ~poll:(fun () -> Proof_trace.work 1) action) in
  match result with
  | Ok result -> result, report
  | Error (error, _) -> raise error
let prove target =
  let control = Search_control.start Search_control.default in
  Bitvector_route.prove ~interfaces:(Theory.reflections theory) (environment control) target

let () =
  run "ordinary by sat shares checked word compilation and replay" (fun () ->
      let checked, report = recorded "public ordinary word sat method" (fun () ->
          check_document theory {|theory NativeWordSat where
open import Data.Word.Bitwise
import Data.Word.Order
open import Data.Word.Ring
open import Data.Word.Type
import Logic.SMT.BitVector.Compilation.Counterexamples
open import Sets.Finite.Dimension

lemma addition_mask:
  fixes x y : word 2
  shows ((x + y) AND 1) = ((x XOR y) AND 1)
by (sat (work 2000000))
|}) in
      check_ok "sat syntax uses the canonical checked word interface" checked;
      check "sat uses the native bitvector search" (entered "bitvector native SAT" report.root);
      check "sat replays the same kernel certificate" (entered "bitvector kernel replay" report.root);
      check "sat transports the theorem to the source word equation"
        (entered "bitvector source transport" report.root));
  run "ordinary by sat combines independently checked word conclusions" (fun () ->
      let checked, report = recorded "public compound word sat method" (fun () ->
          check_document theory {|theory CompoundWordSat where
open import Data.Word.Bitwise
import Data.Word.Order
open import Data.Word.Ring
open import Data.Word.Type
import Logic.SMT.BitVector.Compilation.Counterexamples
open import Sets.Finite.Dimension

lemma paired_identities:
  fixes x y : word 1
  shows x + y = (x XOR y) ∧ (x AND x) = x
by (sat (work 2000000))
|}) in
      check_ok "sat reconstructs a conjunction of supported word equations" checked;
      check "a compound word conclusion still reaches checked native search"
        (entered "bitvector native SAT" report.root);
      check "the compound conclusion is assembled from kernel-replayed leaves"
        (entered "bitvector kernel replay" report.root));
  run "zero observations use their nested word carrier and checked source bridge" (fun () ->
      let checked, report = recorded "public zero observation" (fun () ->
          check_document theory {|theory NativeZeroObservation where
open import Data.Word.Bitwise
open import Data.Word.Ring
open import Data.Word.Type
open import Foundations.DecidableEquality
import Logic.SMT.BitVector.Compilation.Counterexamples
open import Sets.Finite.Dimension

lemma zero_xor:
  fixes x : word 2
  shows ((x XOR x) == 0) = ((0 : word 2) == 0)
by sat
|}) in
      check_ok "the public profile proves a Boolean equality through the observed word carrier" checked;
      check "the two-expression zero compiler reaches native SAT"
        (entered "bitvector zero native SAT" report.root);
      check "the zero certificate is independently kernel reconstructed"
        (entered "bitvector zero kernel replay" report.root);
      check "zero equivalence is transported to the original Boolean equality"
        (entered "bitvector zero source transport" report.root));
  run "the ALU-shaped reduction tree is a direct zero-observation sat goal" (fun () ->
      let checked, report = recorded "ALU-shaped zero observation" (fun () ->
          check_document theory {|theory NativeZeroTree where
open import Data.Word.Bitwise
open import Data.Word.Ring
open import Data.Word.Shift
open import Data.Word.Type
import Arithmetic.Natural.Addition
open import Foundations.DecidableEquality
import Logic.SMT.BitVector.Compilation.Counterexamples
open import Sets.Finite.Dimension

lemma zero_tree:
  fixes value : word 8
  shows
    (((((value OR (value >> 4)) OR
       ((value OR (value >> 4)) >> 2)) OR
       (((value OR (value >> 4)) OR
         ((value OR (value >> 4)) >> 2)) >> 1)) AND 1) == 0) =
      (value == 0)
by (sat (work 10000000))
|}) in
      check_ok "the zero-detector observation is discharged without an ALU-specific rule" checked;
      check "the ALU-shaped goal uses exactly one zero-observation search"
        (count "bitvector zero native SAT" report.root = 1));
  run "false and unsupported Boolean observations grant no word theorem" (fun () ->
      let false_goal = goal "((x : word 2) == 0) = ((x + 1) == 0)" in
      let false_result, false_report = recorded ~work:4_000_000 "false zero observation"
          (fun () -> Bitvector_route.prove ~work:2_000_000 ~interfaces:(Theory.reflections theory)
              (environment (Search_control.start Search_control.default)) false_goal) in
      check "a genuine zero-status counterexample is reported as a candidate"
        (match false_result with
         | Error message -> contains message "zero-observation search returned a candidate model"
         | Ok _ -> false);
      check "the false observation is searched only once"
        (count "bitvector zero native SAT" false_report.root = 1);
      let unsupported = goal "((x : word 2) == y) = True" in
      let result, report = recorded "unsupported Boolean observation" (fun () -> prove unsupported) in
      check "a nonzero comparison does not match the checked zero-values schema"
        (match result with Error _ -> true | Ok _ -> false);
      check "schema refusal occurs before native zero search"
        (not (entered "bitvector zero native SAT" report.root)));
  run "zero-observation work bounds remain authoritative" (fun () ->
      let target = goal "((x : word 2) XOR x == 0) = ((0 : word 2) == 0)" in
      let invoke work control = Bitvector_route.prove ~work ~interfaces:(Theory.reflections theory)
          (environment control) target in
      check "an exhausted zero-observation allowance remains a resource failure"
        (match invoke 1 (Search_control.start Search_control.default) with
         | _ -> false | exception Search_control.Resource_limit _ -> true);
      let proof = match invoke 2_000_000 (Search_control.start Search_control.default) with
        | Ok proof -> proof | Error message -> failwith message in
      check "a sufficient allowance reconstructs the exact constructive Boolean goal"
        (is_constructive proof && Kernel.alpha_equal (Kernel.conclusion proof) target.w));
  (* The engine chooses a Skolem witness of a fact over words whatever its
     matrix, since the words are finitely many; but an uninterpreted
     predicate is neither stable under double negation nor decided, so
     replay discharges the choice only by reductio, at grade C, and refuses
     it below C for want of laws. *)
  run "a Skolem witness of an unstable matrix over words replays only at C" (fun () ->
      let document grade =
        Printf.sprintf {|theory SkolemWords where
open import Data.Word.Type
import Logic.SMT.BitVector.Theory.Reflection
open import Sets.Finite.Dimension

lemma%s chosen_word:
  fixes f g : word 2 → prop
    and c : word 2
    and p : prop
  shows g c ⇒ ((∀x. f x) ⇒ p) ⇒ ¬p ⇒ (∀y. f y ∧ g y) ⇒ ⊥
by smt
|} grade in
      check_ok "the choice is discharged by reductio at C" (check_document theory (document " (at grade C)"));
      match check_document theory (document "") with
      | Ok _ -> check "the choice was discharged below C" false
      | Error diagnostic ->
          let message = diagnostic.Diagnostic.message in
          check ("below C, replay refuses for want of a stable matrix: " ^ message)
            (contains message "stable under double negation"));
  finish ()
