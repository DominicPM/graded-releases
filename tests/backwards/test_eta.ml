(** Refuse facts whose conclusions differ from the goal after conversion. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories = ["Arithmetic.Natural.Basic"] end)

let initial = Theory.import ~name:(Theory_name.of_string "Eta") Fixture.theory []
let checked body = check_theory initial "Eta" body

let () =
  run "a goal differing from its fact beyond eta is still refused" (fun () ->
      rejected "exact" ~code:"proof.failed" ~message:"exact: the theorem does not prove the goal" (checked {|
lemma not_eta:
    fixes a : ℕ → α
      and P : (ℕ → α) → prop
  assumes held: P (λn. a (Suc n))
    shows P a
using held
by (exact this)
|}));
  run "a rule at a different argument is refused" (fun () ->
      rejected "rule" ~code:"proof.failed" ~message:"rule: the theorem's conclusion does not match the goal"
        (checked {|
lemma wrong_argument:
    fixes f : nat → α
      and P : (nat → α) → prop
  assumes step: ∀x : nat. P (λn. f n) ⇒ P (λn. f (Suc n))
  shows P f
by (rule step)
|}));
  run "a fact at a different numeral is refused" (fun () ->
      rejected "exact" ~code:"proof.failed" ~message:"exact: the theorem does not prove the goal" (checked {|
lemma not_reduced:
    fixes P : ℕ → prop
  assumes held: P (Suc Zero)
    shows P 0
using held
by (exact this)
|}));
  finish ()
