(** A supplied fact discharges a higher-order premise.  [limit_abs] assumes
    [lim n → ∞. s n = l], that is [(λn. s n) ⟶ 𝓝 l along at_top], which
    applies its variable [s] to a bound variable.  A fact whose sequence is
    an abstraction that is not [s] up to eta, such as [λn. t (Suc n)], meets
    it only by higher-order matching, with [s] the abstraction itself, as
    [rule] meets the same fact; the redexes the instance leaves are reduced,
    so the result states the goal as written and serves again as a supplied
    fact.  A fact of another shape is still refused. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Field.Ordered"; "Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.OrderedSemiring";
         "Algebra.Ring.Absolute"; "Algebra.Ring.Basic"; "Algebra.Semiring"; "Analysis.Sequence.Limit";
         "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Basic"] end)

let initial = Theory.import ~name:(Theory_name.of_string "PatternPremise") Fixture.theory []

let preamble = {|open Analysis.Sequence.Limit
open Algebra.Field.Ordered
open Algebra.Ring.Absolute
|}

let checked body = check_theory initial "PatternPremise" (preamble ^ body)

let probe assumption goal method_ = Printf.sprintf {|
lemma probe:
    fixes α : {linear_ordered_field}
      and t : ℕ → α
      and u : α → ℕ → α
      and v : ℕ → ℕ → α
      and a b : α
  assumes h: %s
    shows %s
by %s
|} assumption goal method_

let () =
  List.iter (fun (assumption, goal, method_) ->
      run (method_ ^ " proves " ^ goal) (fun () -> check_ok method_ (checked (probe assumption goal method_))))
    ["lim n → ∞. t n = 0", "lim n → ∞. |t n| = |0|", "(exact limit_abs[OF h])";
     "lim n → ∞. t (Suc n) = 0", "lim n → ∞. |t (Suc n)| = |0|", "(exact limit_abs[OF h])";
     "lim n → ∞. t (Suc n) = 0", "lim n → ∞. |t (Suc n)| = |0|", "(rule limit_abs[OF h])";
     "lim n → ∞. u (b - a) (Suc n) = a", "lim n → ∞. |u (b - a) (Suc n)| = |a|", "(exact limit_abs[OF h])";
     "lim n → ∞. v n n = a", "lim n → ∞. |v n n| = |a|", "(exact limit_abs[OF h])";
     "lim n → ∞. t (Suc n) = 0", "lim n → ∞. ||t (Suc n)|| = ||0||", "(exact limit_abs[OF limit_abs[OF h]])"];
  run "a fact of another shape does not discharge the premise" (fun () ->
      rejected "OF" ~code:"proof.fact_transformation"
        ~message:"OF: the 1st supplied fact does not match the fact's next premise"
        (checked (probe "t (Suc 0) = 0" "lim n → ∞. |t (Suc n)| = |0|" "(exact limit_abs[OF h])")));
  finish ()
