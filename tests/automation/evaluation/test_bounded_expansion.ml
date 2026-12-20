(** Refusals from the bounded-quantifier expansion procedure. *)

open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Arithmetic.Natural.Basic"; "Arithmetic.Natural.Comparison"; "Data.Boolean.Basic"] end)

let header = {|open Arithmetic.Natural.Basic
open Data.Boolean.Basic
|}

let check_lemmas body = check_document Fixture.theory ("theory BoundedExpansion where\n" ^ header ^ body ^ "\n")

let refuses name ~message body =
  match check_lemmas body with
  | Error (diagnostic : Diagnostic.t) ->
      check (name ^ ": " ^ diagnostic.message) (contains diagnostic.message message)
  | Ok _ -> check (name ^ " (accepted)") false

let () =
  run "only a closed bound at the naturals is expanded" (fun () ->
      refuses "a bound with a variable" ~message:"nothing to simplify" {|lemma open_bound:
  fixes f : ℕ → prop
  shows (∀x < n. f x) ⇔ f 0
by (simp only: bounded_quantifiers)|});
  run "the procedure applies only where a proof cites it" (fun () ->
      refuses "uncited" ~message:"nothing to simplify" {|lemma uncited:
  fixes f : ℕ → prop
  shows (∀x < 3. f x) ⇔ f 0 ∧ f 1 ∧ f 2
by (simp only: literal_arithmetic)|});
  finish ()
