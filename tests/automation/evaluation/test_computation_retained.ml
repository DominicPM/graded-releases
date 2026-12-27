(** Compute evaluates once a closed term whose evaluation was expensive,
    however many leaves rebuild it and however many other terms come
    between them. *)
open Graded
open Kernel
open Syntax
open Check

module Fixture = Fixture.Make (struct let theories = ["Data.Boolean.Basic"; "Data.List.Basic"] end)

(* The recent entries of a memo, which an evaluation between two leaves
   overflows here. *)
let recent = 1 lsl 16

let turns = 8193

let source = Printf.sprintf {|
theory ComputationRetained where
open import Data.Boolean.Basic
open import Data.List.Basic

data label = L1 | L2 | L3

/// Whether a label is the first.
fun home : label → bool where
  home L1 = True |
  home L2 = False |
  home L3 = False

/// The label a turned n times, one rewrite for each turn.
fun spin : ℕ → label → label where
  spin Zero a = a |
  spin (Suc n) L1 = spin n L2 |
  spin (Suc n) L2 = spin n L3 |
  spin (Suc n) L3 = spin n L1

/// Counting n down, a term apart for each m.
fun count : ℕ → ℕ → bool where
  count Zero m = True |
  count (Suc n) m = count n m

/// At each of n + 1 leaves, the closed turn of a rebuilt by instantiation,
/// with a count between consecutive leaves.
fun leaves : ℕ → label → bool where
  leaves Zero a = home (spin %d a) |
  leaves (Suc n) a = (if home (spin %d a) then (if count %d n then leaves n a else False) else False)
|} turns turns recent

let theory = (success (check_document Fixture.theory source)).theory
let signature = Theory.signature theory
let parse = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory)
let frame = Tactics.mk_goal ~bound:World.intuitionistic truth_term
let environment control =
  let algebra = Theory.algebra theory ~control ~show:(fun _ -> "retained computation") in
  Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra

(* The kernel work of evaluating [text] in a fresh evaluator, whose value
   must be [expected]. *)
let measure text expected =
  let input = parse text in
  let control = Search_control.start {Search_control.default with max_steps = max_int} in
  let env = environment control in
  let started = Unix.gettimeofday () in
  let proof, work = Check.work (fun () ->
      Computation.protect_callbacks env @@ fun env ->
      Computation.evaluate (Computation.evaluator env frame []) input) in
  Check.measure "%s: %d work, %.3f s" text work (Unix.gettimeofday () -. started);
  check (Printf.sprintf "%s is exact checked constructive evidence" text)
    (closed_constructive proof && Signature.admits signature proof
     && alpha_equal (left_side (conclusion proof)) input
     && alpha_equal (right_side (conclusion proof)) (parse expected));
  work

let () =
  run "a closed result rebuilt at many leaves is computed once" (fun () ->
    let turn = measure (Printf.sprintf "spin %d L1" turns) "L1" in
    let between = measure (Printf.sprintf "count %d 0" recent) "True" in
    let all = measure "leaves 2 L1" "True" in
    Check.measure "three leaves cost %.2f turns beyond their counts"
      (float_of_int (all - 2 * between) /. float_of_int turn);
    check "three leaves with two counts between them cost less than two turns and the counts"
      (all < 2 * turn + 2 * between));
  finish ()
