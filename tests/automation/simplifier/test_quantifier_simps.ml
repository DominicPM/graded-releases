(** The simplifier needs evidence of an inhabitant before removing a
    vacuous quantifier over a type that may be empty. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories = [] end)

let initial = Theory.import ~name:(Theory_name.of_string "QuantifierSimps") Fixture.theory []
let checked body = check_theory initial "QuantifierSimps" body

(* With no element of [α] in sight, [∃x : α. ⊤] may be false. *)
let no_element = {|
lemma vacuous_without_element:
  shows ∃x : α. ⊤
by simp
|}

let () =
  run "a vacuous existential over a type that may be empty stays" (fun () ->
      rejected "no element" ~code:"proof.failed" ~message:"simp: nothing to simplify" (checked no_element));
  run "independent conjuncts cannot manufacture a type's inhabitant" (fun () ->
      rejected "a possibly empty index" ~code:"proof.failed" ~message:"simp: nothing to simplify"
        (checked {|
lemma no_conjunct:
  shows (∀x : α. A ∧ P x) ⇔ (A ∧ (∀x : α. P x))
by simp|}));
  finish ()
