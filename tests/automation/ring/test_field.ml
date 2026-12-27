(* Residual denominators and refusal diagnostics from the field method. *)

open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Field.Basic"; "Algebra.Field.Ordered"; "Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.OrderedSemiring";
     "Algebra.Ring.Basic"; "Algebra.Ring.Ordered"; "Algebra.Semiring"; "Arithmetic.Natural.Basic"] end)

let theory = Fixture.theory

let header = {|open Algebra.Field.Basic
open Algebra.Field.Ordered
open Algebra.Group.Basic
open Algebra.Monoid
open Algebra.OrderedSemiring
open Algebra.Ring.Basic
open Algebra.Ring.Ordered
open Algebra.Semiring
|}

let check_lemmas body = check_document theory ("theory FieldExamples where\n" ^ header ^ body ^ "\n")

let accepts name body =
  match check_lemmas body with
  | Ok _ -> check name true
  | Error (diagnostic : Diagnostic.t) -> check (name ^ ": " ^ Diagnostic.to_string diagnostic) false

let refuses name ~message body =
  match check_lemmas body with
  | Error (diagnostic : Diagnostic.t) ->
      (* What is left to prove is shown beside the message, as the goals. *)
      let shown = Diagnostic.to_string diagnostic in
      check (name ^ ": " ^ shown) (contains shown message)
  | Ok _ -> check (name ^ " (accepted)") false

let proves name body = check_ok name (check_lemmas body)

let () =
  run "variables named like the method's own scaffolding are variables of the goal" (fun () ->
      proves "the names the field method uses for its laws" {|lemma scaffolding:
    fixes α : {field}
      and field_x field_y : α
  assumes field_y ≠ 0
    shows field_x / field_y ⋅ field_y = field_x
using assms
by field|});

  run "a numeral denominator at an abstract field is not assumed nonzero" (fun () ->
      refuses "characteristic" ~message:"2 ≠ 0" {|lemma halves_anywhere:
    fixes α : {field}
      and x : α
    shows x / 2 + x / 2 = x
by field|});

  run "an identity false at a zero denominator leaves its nonzeroness to prove" (fun () ->
      refuses "zero" ~message:"x ≠ 0" {|lemma unit:
    fixes α : {field}
      and x : α
    shows x ⋅ x⁻¹ = 1
by field|});

  run "a carrier with no inverse is refused" (fun () ->
      refuses "natural" ~message:"field: ℕ has no field structure here" {|lemma natural:
    fixes x y : ℕ
    shows x + y = y + x
by field|});

  run "a false identity is refused with the cleared difference" (fun () ->
      refuses "false" ~message:"field: clearing the denominators" {|lemma wrong:
    fixes α : {field}
      and x : α
  assumes x ≠ 0
    shows 1 / x + 1 / x = 1 / x
using assms
by field|});

  run "the numeral denominators of an ordered field are nonzero" (fun () ->
      accepts "halves" {|lemma halves_ordered:
    fixes α : {linear_ordered_field}
      and x : α
    shows x / 2 + x / 2 = x
by field|});

  run "an equation among the facts is used as ring uses it" (fun () ->
      accepts "vanishing term" {|lemma vanishing_half_term:
    fixes α : {linear_ordered_field}
      and t s c : α
  assumes c = 0
    shows t ⋅ s - c ⋅ t ⋅ t / 2 = t ⋅ s
using assms
by field|};
      accepts "vanishing at a denominator" {|lemma vanishing_numerator:
    fixes α : {field}
      and x y c : α
  assumes y ≠ 0
      and c = 0
    shows (x + c ⋅ x) / y = x / y
using assms
by field|};
      refuses "unrelated equation" ~message:"field: clearing the denominators" {|lemma unrelated:
    fixes α : {linear_ordered_field}
      and t s c d : α
  assumes d = 0
    shows t ⋅ s - c ⋅ t ⋅ t / 2 = t ⋅ s
using assms
by field|});

  finish ()
