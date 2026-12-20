(** Locale lemmas instantiated inside their reopened locale.  [ball_open]
    and [centre_in_ball] quantify a point [x] of the locale's type [α] and a
    radius [r]; a lemma of the same context that fixes [x : α], in its
    statement or by [for], names that very type, so [of x r] instantiates
    them.  Terms supplied in the wrong order, or of a type of the lemma's
    own, are refused, and the refusal names the parameter whose rigid type
    the term would instantiate. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Field.Ordered"; "Sets.Set.Basic"; "Topology.Space"; "Topology.Metric.Basic";
        "Topology.Metric.Topology"] end)

let initial = Theory.import ~name:(Theory_name.of_string "LocaleInstantiation") Fixture.theory []

let preamble = {|open Algebra.Field.Ordered
open Sets.Set.Basic
open Topology.Space
open Topology.Metric.Basic
open Topology.Metric.Topology
|}

let checked body = check_theory initial "LocaleInstantiation" (preamble ^ body)

(* A proposition whose local fact is proved from [facts]. *)
let neighbourhood facts = Printf.sprintf {|
context MetricSpace where
  proposition probe:
    fixes x : α
    shows ∀r > 0. ball dist x r ⊆ V ⇒ (∃U ∈ metric_topology dist. x ∈ U ∧ U ⊆ V)
  proof -
    have backward: ∃U ∈ metric_topology dist. x ∈ U ∧ U ⊆ V if 0 < r and ball dist x r ⊆ V for r
      using that %s
      by (witness (ball dist x r); auto)
    then show ?thesis
      by auto
  qed
end
|} facts

let rigid ordinal = Printf.sprintf
    "of: the %s term would instantiate the rigid type α of parameter x; this proof's variables or the fact's assumptions depend on α" ordinal

let () =
  run "terms in the wrong order are refused, naming the parameter" (fun () ->
      rejected "of" ~code:"proof.fact_transformation" ~message:(rigid "1st")
        (checked (neighbourhood "ball_open[of x r] centre_in_ball[of r x]")));
  run "a variable of a statement's own type does not instantiate the locale's" (fun () ->
      rejected "of" ~code:"proof.fact_transformation" ~message:(rigid "1st") (checked {|
context MetricSpace where
  lemma probe:
      fixes x : γ
        and y : α
        and r : β
      shows ball dist y r ∈ metric_topology dist
  using ball_open[of x r]
  by simp
end
|}));
  finish ()
