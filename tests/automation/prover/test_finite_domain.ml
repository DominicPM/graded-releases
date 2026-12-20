(** Finite-domain polarity selection, countermodels and unbounded witnesses. *)

open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Arithmetic.Natural.Basic"; "Arithmetic.Natural.Comparison"; "Data.Boolean.Basic"] end)

let header = {|open Arithmetic.Natural.Basic
open Data.Boolean.Basic
|}

let check_lemmas body = check_document Fixture.theory ("theory FiniteDomain where\n" ^ header ^ body ^ "\n")

let refuses name ~message body =
  match check_lemmas body with
  | Error (diagnostic : Diagnostic.t) ->
      check (name ^ ": " ^ diagnostic.message) (contains diagnostic.message message)
  | Ok _ -> check (name ^ " (accepted)") false

(* The finite-domain facts of a proposition over a function [c]. *)
let facts text =
  let theory = Fixture.theory in
  let control = Search_control.start Search_control.default in
  let algebra = Theory.algebra theory ~control ~show:(Printer.string_of_term (Printer.options (Theory.syntax theory))) in
  let environment = Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra in
  let c, body = Syntax.destruct_abstraction (Theory.parse_term theory ("λc : ℕ → ℕ. " ^ text)) in
  Finite_domain.facts environment (Tactics.mk_goal ~bound:World.intuitionistic ~ctx:[c] body) []

(* The facts concluding [atom] and those concluding its negation. *)
let concluding atom facts =
  let theory = Fixture.theory in
  let atom = Syntax.destruct_abstraction (Theory.parse_term theory ("λc : ℕ → ℕ. " ^ atom)) |> snd in
  let rec last t = if Syntax.is_implication t then last (snd (Syntax.destruct_implication t)) else t in
  let conclusions = List.map (fun fact -> last (Kernel.conclusion fact)) facts in
  List.length (List.filter (Kernel.alpha_equal atom) conclusions),
  List.length (List.filter (Kernel.alpha_equal (Syntax.make_negation atom)) conclusions)

let () =
  run "an atom of one sign has facts of the other only" (fun () ->
      (* [c 0 = c 1] occurs positively in the goal, so the refutation of
         its negation needs only the facts that conclude it. *)
      let positive = facts "c 0 < 3 ⇒ c 1 < 3 ⇒ c 0 = c 1" in
      check "the goal's atom has the facts concluding it, one for each value"
        (concluding "c 0 = c 1" positive = (3, 0));
      (* As a premise it is assumed, and only its refutations are needed. *)
      let premise = facts "c 0 < 3 ⇒ c 1 < 3 ⇒ c 0 = c 1 ⇒ ⊥" in
      check "the premise's atom has the facts concluding its negation"
        (concluding "c 0 = c 1" premise = (0, 6));
      let both = facts "c 0 < 3 ⇒ c 1 < 3 ⇒ (c 0 = c 1 ⇔ c 0 = 0)" in
      check "an atom of both signs has every fact" (concluding "c 0 = c 1" both = (3, 6)));
  run "a false bounded consequence reports a candidate model" (fun () ->
      refuses "a false consequence" ~message:"candidate model" {|lemma false:
  fixes colour : ℕ → ℕ
  shows (∀n < 3. colour n < 2) ⇒ colour 0 = colour 1
by (simp only: bounded_quantifiers; sat)|});
  run "a natural unknown without a bound is refused" (fun () ->
      refuses "an unbounded number" ~message:"has no bound" {|lemma unbounded:
  shows ∃n : ℕ. n + n = 6
by sat|});
  finish ()
