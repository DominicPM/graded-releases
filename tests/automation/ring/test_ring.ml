(* The ring method's refusals and diagnostics.  What it proves is proved
   throughout the library, which checking the Standard library covers; what
   it refuses, and how it reports a refusal, the library cannot show. *)

open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.BigOperators.FiniteSet"; "Algebra.BigOperators.Interval"; "Algebra.BigOperators.List";
     "Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.OrderedSemiring"; "Algebra.Repetition"; "Algebra.Ring.Basic";
     "Algebra.Semiring"; "Arithmetic.Integer.Basic"; "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Algebra";
     "Arithmetic.Natural.Basic"; "Data.List.Basic"; "Data.Word.Ring"; "Data.Word.Type"; "Sets.Finite.Dimension";
     "Sets.Finite.Set"; "Sets.Set.Basic"] end)

let theory = Fixture.theory

let header = {|open Algebra.BigOperators.Interval
open Algebra.Group.Basic
open Algebra.Monoid
open Algebra.Ring.Basic
open Algebra.Semiring
|}

(* The words of a given width are the types of that many elements, written
   as numerals. *)
let word_header = header ^ {|open Algebra.Repetition
open Sets.Finite.Dimension
open Data.Word.Ring
open Data.Word.Type
open Sets.Set.Basic
notation type width_numerals : n:numeral at 1001 = binary unit double double_successor n
|}

(* A theory of the given lemmas over the fixture. *)
let check_lemmas ?(header = header) body = check_document theory ("theory RingExamples where\n" ^ header ^ body ^ "\n")

(* A refusal is pinned by the ring method's own message, with the diagnostic
   code of a failed method. *)
let refuses ?header name ~message body =
  match check_lemmas ?header body with
  | Error (diagnostic : Diagnostic.t) ->
      check (name ^ ": " ^ (Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message)
        ((Diagnostic.code_name diagnostic.code) = "proof.failed" && String.starts_with ~prefix:message diagnostic.message)
  | Ok _ -> check (name ^ " (accepted)") false

let proves ?header name body = check_ok name (check_lemmas ?header body)

let () =
  run "variables named like the method's own scaffolding are variables of the goal" (fun () ->
      proves "the names the normaliser uses for its laws" {|lemma scaffolding:
  fixes ring_x ring_y ring_z ring_k ring_m ring_n : ℕ
  shows (ring_x + ring_y) ⋅ ring_z + ring_k = ring_z ⋅ ring_y + ring_x ⋅ ring_z + ring_k
by ring|});
  run "opaque higher-order atoms are canonical up to eta" (fun () ->
      proves "eta-equivalent atoms cancel after commutation" {|lemma eta_atom:
  fixes β : {additive_comm_monoid}
    and w : κ → β
    and S : (κ → β) → β
    and a : β
  shows S w + a = a + S (λx. w x)
by ring|};
      proves "eta-equivalent atoms use equality assumptions" {|lemma eta_assumption:
  fixes β : {comm_ring}
    and w : κ → β
    and S : (κ → β) → β
    and a b : β
  assumes same: S w = a
  shows S (λx. w x) ⋅ b = b ⋅ a
using same by ring|};
      refuses "different higher-order arguments remain distinct" ~message:"ring: the two sides differ" {|lemma different_functions:
  fixes β : {additive_comm_monoid}
    and w : κ → β
    and g : κ → κ
    and S : (κ → β) → β
    and a : β
  shows S w + a = a + S (λx. w (g x))
by ring|});
  (* A big operator is an atom, but two whose bodies are equal as
     polynomials are one atom: a refused goal with two such atoms over the
     same range is read again with their bodies normalised. *)
  run "big operators with ring-equal bodies are one atom" (fun () ->
      let header = header ^ "open Algebra.BigOperators.FiniteSet\nopen Algebra.BigOperators.List\nopen Data.List.Basic\nopen Sets.Finite.Set\n" in
      let refusal = match check_lemmas ~header {|lemma different_bodies:
  fixes α : {comm_ring}
    and f g : ℕ → α
    and a : α
    and n : ℕ
  shows (Σi < n. a ⋅ f i) = (Σi < n. g i ⋅ a)
by ring|} with
        | Error (diagnostic : Diagnostic.t) -> diagnostic.message
        | Ok _ -> "(accepted)" in
      check ("bodies that differ are refused: " ^ refusal) (String.starts_with ~prefix:"ring: the two sides differ by" refusal);
      check ("the normalised bodies keep their binders: " ^ refusal)
        (contains refusal "Σi < n." && not (contains refusal "bound"));
      refuses ~header "different ranges" ~message:"ring: the two sides differ by" {|lemma different_ranges:
  fixes α : {comm_ring}
    and f : ℕ → α
    and a : α
    and m n : ℕ
  shows (Σi < m. a ⋅ f i) = (Σi < n. f i ⋅ a)
by ring|};
      refuses ~header "different index sets" ~message:"ring: the two sides differ by" {|lemma different_sets:
  fixes α : {comm_ring}
    and s t : finite_set ι
    and f : ι → α
    and a : α
  shows (Σi ∈ s. a ⋅ f i) = (Σi ∈ t. f i ⋅ a)
by ring|};
      refuses ~header "sums and products" ~message:"ring: the two sides differ by" {|lemma sum_product:
  fixes α : {comm_ring}
    and f : ℕ → α
    and n : ℕ
  shows (Σi < n. f i ⋅ 1) = (∏i < n. f i)
by ring|});
  run "an unusable assumption is reported in a semiring without negation" (fun () ->
      refuses "an unusable assumption is reported without negation" ~message:"ring: the two sides differ" {|lemma unused_natural:
  fixes x y : ℕ
  assumes h: x + y = 1
  shows x = 1
using h by ring|});
  run "a false identity is refused with the difference of its sides" (fun () ->
      refuses "not an identity" ~message:"ring: the two sides differ by" {|lemma wrong:
  fixes α : {comm_ring}
    and u v : α
  shows (u + v) ^ 2 = u ^ 2 + v ^ 2
by ring|};
      refuses "no characteristic is assumed" ~message:"ring: the two sides differ by" {|lemma two:
  fixes α : {comm_ring}
  shows (1 : α) + 1 = 0
by ring|};
      refuses "an unusable assumption does not help" ~message:"ring: the two sides differ by" {|lemma unused:
  fixes α : {comm_ring}
    and x y : α
  assumes h: x + y = 1
  shows x = 1
using h by ring|});
  run "the difference is printed in the goal's notation" (fun () ->
      let message body = match check_lemmas body with
        | Error (diagnostic : Diagnostic.t) -> diagnostic.message
        | Ok _ -> "(accepted)" in
      let atoms = message {|lemma atoms:
  fixes α : {comm_ring}
    and f : ℕ → α
  shows (Σi < Zero. f i) ⋅ (Σi < Zero. f i) = (Σi < Zero. f i) + 0
by ring|} in
      check ("no explicit constants: " ^ atoms)
        (String.starts_with ~prefix:"ring: the two sides differ by" atoms && not (contains atoms "@c("));
      check ("the atoms are written as the goal writes them: " ^ atoms) (contains atoms "Σi < Zero. f i");
      let long = message {|lemma long:
  fixes α : {comm_ring}
    and u v : α
  shows (u + v) ^ 9 = 0
by ring|} in
      check ("a long difference is cut short: " ^ long)
        (not (contains long "@c(") && contains long "(2 more monomials)"));
  run "noncommutative settings and other goals are refused" (fun () ->
      refuses "a false universally quantified identity" ~message:"ring: the two sides differ by" {|lemma wrong_pointwise:
  fixes α : {comm_ring}
  shows ∀x y : α. x ⋅ y = x + y
by ring|};
      refuses "a ring that need not commute" ~message:"ring: the two sides differ by" {|lemma noncommutative:
  fixes α : {ring}
    and u v : α
  shows u ⋅ v = v ⋅ u
by ring|};
      refuses "a group has no products" ~message:"ring: the two sides differ by" {|lemma group_products:
  fixes α : {additive_comm_group}
    and u v : α
  shows u + v = v
by ring|};
      refuses "a monoid is no semiring" ~message:"ring: α has no additive commutative monoid structure here" {|lemma monoid:
  fixes α : {multiplicative_comm_monoid}
    and u v : α
  shows u ⋅ v = v ⋅ u
by ring|};
      refuses "a proposition is not a ring element" ~message:"ring: the goal is not an equation between ring elements" {|lemma conjunction:
  fixes α : {comm_ring}
    and u : α
  shows u = u ∧ u = u
by ring|});
  run "an identity that fails modulo the width is refused" (fun () ->
      let message body = match check_lemmas ~header:word_header body with
        | Error (diagnostic : Diagnostic.t) -> diagnostic.message
        | Ok _ -> "(accepted)" in
      let refused name ?(suffix = " modulo 256") expected body =
        let actual = message body in
        check_eq name ~show:Fun.id ("ring: the two sides differ by " ^ expected ^ suffix) actual in
      refused "a variable is not zero" "x" {|lemma nonzero:
  fixes x : word 8
  shows x = 0
by ring|};
      refused "one is not zero" "(1 : word 8)" {|lemma one_nonzero:
  shows (1 : word 8) = 0
by ring|};
      refused "the modulus of a wider word does not vanish" ~suffix:" modulo 65536" "256 ⋅ x" {|lemma wider:
  fixes x : word 16
  shows x ⋅ 256 = 0
by ring|};
      refused "half the modulus is not zero" "128 ⋅ x" {|lemma half:
  fixes x : word 8
  shows x ⋅ 128 = 0
by ring|};
      refused "the residue of an off-by-one coefficient" "-x" {|lemma off_by_one:
  fixes x : word 8
  shows x ⋅ 255 = x ⋅ 256
by ring|};
      refused "a difference is shown as the residue nearest zero" "(1 : word 8)" {|lemma shifted:
  fixes x : word 8
  shows x = x + 255
by ring|};
      refused "a polynomial identity only as a function is not proved" "128 ⋅ x + 128 ⋅ (x ⋅ x)" {|lemma even_products:
  fixes x : word 8
  shows x ⋅ x ⋅ 128 + x ⋅ 128 = 0
by ring|};
      refused "a coefficient that does not reduce" "-(3 ⋅ x)" {|lemma unreduced:
  fixes x : word 8
  shows x ⋅ 254 = - x ⋅ 255
by ring|};
      refused "the wrong power" "-1 + x ⋅ x" {|lemma square:
  fixes x : word 8
  shows (x + 1) ⋅ (x + 255) = 0
by ring|});
  run "symbolic widths use the law as a rewrite" (fun () ->
      proves ~header:word_header "the count of one that vanishes" {|lemma vanishing:
  fixes α : {dimension}
    and x : word α
  shows x ⋅ ((2 ^ dimension_of (univ : set α)) • (1 : word α)) = 0
by ring
lemma vanishing_sum:
  fixes α : {dimension}
    and x y : word α
  shows (x + y) ⋅ ((2 ^ dimension_of (univ : set α)) • (1 : word α)) + x = x
by ring|};
      refuses ~header:word_header "a symbolic width reduces no coefficient" ~message:"ring: the two sides differ by" {|lemma doubled:
  fixes α : {dimension}
    and x : word α
  shows x + x = 0
by ring|});
  run "an assumption of the form m • 1 = 0 gives the modulus" (fun () ->
      let header = header ^ "open Algebra.Repetition\n" in
      refuses ~header "the assumption does not reduce beyond itself" ~message:"ring: the two sides differ by" {|lemma too_small:
  fixes α : {comm_ring}
    and x : α
  assumes h: 8 • (1 : α) = 0
  shows x ⋅ 4 = 0
using h by ring
lemma other_law:
  fixes α : {comm_ring}
    and x : α
  assumes h: 8 • (1 : α) = 0
  shows x ⋅ 8 = x
using h by ring|};
      refuses ~header "a modulus in an assumption is not a law of the type" ~message:"ring: the two sides differ by" {|lemma unassumed:
  fixes α : {comm_ring}
    and x : α
  shows x ⋅ 8 = 0
by ring|});
  run "powers at numerals are read without the natural numbers' multiplication" (fun () ->
      (* A theory of rings that does not import the natural numbers sees
         their addition and numerals but not their multiplication, and still
         reads an exponent such as 2; without the law that powers at a sum
         multiply, a refusal names the theory that registers it. *)
      let theory imports body =
        let text = "theory RingPowers where\n" ^ String.concat "" (List.map (fun name -> "open import " ^ name ^ "\n") imports)
                   ^ body ^ "\n" in
        match Library_fixture.load_with (Foundation.create (Bootstrap.create ())) "RingPowers" text with
        | _ -> "proved"
        | exception Failure message -> message in
      let rings = [ "Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.Numeral"; "Algebra.Ring.Basic"; "Algebra.Semiring" ] in
      let powers = {|/// A square of zero vanishes.
lemma vanishing:
  fixes α : {comm_ring}
    and x c : α
  shows x - c ^ 2 ⋅ 0 ^ 2 = x
by ring

/// A difference of squares of compound terms.
lemma compound:
  fixes α : {comm_ring}
    and p e r t : α
  shows p ⋅ (e - t) ^ 2 = p ⋅ (r - t) ^ 2 + (p ⋅ (e - r)) ⋅ (e + r - 2 ⋅ t)
by ring|} in
      let proved = theory ("Algebra.Repetition" :: rings) powers in
      check ("squares are expanded: " ^ proved) (proved = "proved");
      let refused = theory rings {|/// A square is a product.
lemma square:
  fixes α : {comm_ring}
    and c : α
  shows c ^ 2 = c ⋅ c
by ring|} in
      check ("the law of powers at a sum is named with its owner: " ^ refused)
        (contains refused "x ^ (m + n) = x ^ m ⋅ x ^ n" && contains refused "Algebra.Repetition registers a law that gives it"));
  run "a multiple without multiplication costs the digits of its count" (fun () ->
      (* In an additive monoid, with ℕ's arithmetic visible, a multiple of an
         atom is written by natural scaling at a numeral, and two multiples
         are added by adding their numerals, so thirty thousand copies cost
         a few hundred steps rather than one for each copy. *)
      let body = {|lemma copies:
  fixes α : {additive_comm_monoid}
    and a b : α
  shows 30000 • a + b + 30000 • a = b + 60000 • a
by ring|} in
      let control = Search_control.start {Search_control.default with max_steps = 20_000} in
      let source = Source.make ~uri:"memory:///RingExamples.grd" ~version:0 ("theory RingExamples where\n" ^ header ^ body ^ "\n") in
      let document = success (parse_theory source) in
      match Theory_document.check ~options:{Theory_document.default_check_options with control = Some control}
              (Theory.import ~name:document.name theory []) document with
      | Ok _ -> check (Printf.sprintf "proved in %d steps" (Search_control.used control)) (Search_control.used control < 5_000)
      | Error (diagnostic : Diagnostic.t) -> check ((Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message) false
      | exception Search_control.Resource_limit {message; _} -> check ("exhausted: " ^ message) false);
  run "a polynomial made from terms in any order is in normal form" (fun () ->
      (* A client's polynomial is rendered as the normaliser's own are: its
         terms of one monomial added, zeros dropped and the rest in order,
         so that rendering never meets a zero coefficient. *)
      let term c m = { Ring.c = Big_integer.of_int c; m } in
      let made = Ring.polynomial [ term 3 [ 2; 1 ]; term 0 [ 4 ]; term 5 []; term (-3) [ 1; 2 ]; term 2 [ 3 ]; term 1 [ 0 ];
                                   term 4 [ 3 ] ] in
      check "terms are gathered by monomial, cancelled and ordered"
        ((made :> Ring.mterm list) = [ term 5 []; term 1 [ 0 ]; term 6 [ 3 ] ]);
      check "a constant zero is the polynomial of no terms" (Ring.polynomial [ term 0 [] ] = Ring.zero));
  run "the work of a modular proof is charged and bounded" (fun () ->
      let body = {|lemma wide:
  fixes x : word 128
  shows x ⋅ 0x80000000000000000000000000000000 + x ⋅ 0x80000000000000000000000000000000 = 0
by ring|} in
      let starts_with prefix text = String.starts_with ~prefix text in
      let outcome steps =
        let control = Search_control.start {Search_control.default with max_steps = steps} in
        let source = Source.make ~uri:"memory:///RingExamples.grd" ~version:0
            ("theory RingExamples where\n" ^ word_header ^ body ^ "\n") in
        let document = success (parse_theory source) in
        match Theory_document.check ~options:{Theory_document.default_check_options with control = Some control} (Theory.import ~name:document.name theory []) document with
        | Ok _ -> "proved after " ^ string_of_int (Search_control.used control)
        | Error (diagnostic : Diagnostic.t) -> (Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message
        | exception Search_control.Resource_limit {message; _} -> "exhausted: " ^ message in
      check ("a tiny budget is exhausted, not refused: " ^ outcome 10) (starts_with "proof.resource: " (outcome 10));
      check ("the proof fits the default budget: " ^ outcome 1_000_000) (starts_with "proved after " (outcome 1_000_000));
      check ("the proof is charged for its work: " ^ outcome 1_000_000)
        (match int_of_string_opt (String.sub (outcome 1_000_000) 13 (String.length (outcome 1_000_000) - 13)) with
         | Some used -> used > 50 && used < 20_000
         | None -> false));
  finish ()
