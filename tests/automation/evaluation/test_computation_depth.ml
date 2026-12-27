(** Compute's cost per certified rewrite does not grow with the depth of the
    data it walks. *)
open Graded
open Kernel
open Syntax
open Check

module Fixture = Fixture.Make (struct let theories = ["Data.Boolean.Basic"; "Data.List.Basic"] end)

let source = {|
theory ComputationDepth where
open import Data.Boolean.Basic
open import Data.List.Basic

data label = L1 | L2 | L3

fun next : label → label where
  next L1 = L2 |
  next L2 = L3 |
  next L3 = L1

fun same : label → label → bool where
  same L1 L1 = True |
  same L1 L2 = False |
  same L1 L3 = False |
  same L2 L1 = False |
  same L2 L2 = True |
  same L2 L3 = False |
  same L3 L1 = False |
  same L3 L2 = False |
  same L3 L3 = True

/// A word of labels, built by a recursion that is not tail recursive.
fun word : ℕ → label → list label where
  word Zero a = [] |
  word (Suc n) a = a # word n (next a)

/// A scan of a whole word.
fun all_same : list label → bool where
  all_same [] = True |
  all_same (b # rest) = (if same b b then all_same rest else False)
|}

let theory = (success (check_document Fixture.theory source)).theory
let signature = Theory.signature theory
let parse = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory)
let frame = Tactics.mk_goal ~bound:World.intuitionistic truth_term
let environment control =
  let algebra = Theory.algebra theory ~control ~show:(fun _ -> "depth computation") in
  Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra

(* The work, kernel charges and search steps, of computing the scan of a
   word of [length] labels, with the checked conversion it gives. *)
let measure length =
  let input = parse (Printf.sprintf "all_same (word %d L1)" length) in
  let control = Search_control.start {Search_control.default with max_steps = max_int} in
  let env = environment control in
  let started = Unix.gettimeofday () in
  let proof, work = Check.work (fun () ->
      Computation.protect_callbacks env @@ fun env ->
      Computation.evaluate (Computation.evaluator env frame []) input) in
  let seconds = Unix.gettimeofday () -. started in
  Check.measure "word of %d labels: %d work, %.3f s" length work seconds;
  check (Printf.sprintf "the scan of %d labels is exact checked constructive evidence" length)
    (closed_constructive proof && Signature.admits signature proof
     && alpha_equal (left_side (conclusion proof)) input
     && alpha_equal (right_side (conclusion proof)) (parse "True"));
  work

let () =
  run "the work of a scan grows linearly with the length of the word" (fun () ->
    let short = measure 1000 and long = measure 4000 in
    Check.measure "work ratio for four times the length: %.2f" (float_of_int long /. float_of_int short);
    check "four times the labels cost at most five times the work" (long <= 5 * short));
  finish ()
