(** What [iprover] chooses among in a context with many rules: the
    introduction and elimination rules a theory registers are offered to
    every call, so a step the search could take without a choice, left to
    the choices instead, is tried behind every one of them that connects to
    the goal, at every level of the search.  Search steps, unlike elapsed
    time, do not depend on the machine. *)
open Graded
open Check

let theories = ["Data.List.Basic"; "Data.List.Permutation"]

module Fixture = Fixture.Make (struct let theories = theories end)

let preamble = String.concat "" (List.map (fun t -> "open " ^ t ^ "\n") theories)

(* The theory [body] declares, checked under a fresh control, and the
   search steps it took. *)
let checked body =
  let control = Search_control.start Search_control.default in
  let result = check_document ~control Fixture.theory ("theory IproverChoices where\n" ^ preamble ^ body) in
  (result, Search_control.used control)

let within name bound body =
  let result, used = checked body in
  check_ok name result;
  check (Printf.sprintf "%s: %d search steps" name used) (used <= bound)

(* The theory [body] declares, checked under a control allowing [steps]
   search steps that cancels the check once it has been polled [polls]
   times.  Kernel work polls the control as well as search steps do, so
   work that charges no search step is bounded too, by a count that does
   not depend on the machine.  Gives whether the theory checked and
   whether the check was cancelled. *)
let bounded ~steps ~polls body =
  let count = ref 0 in
  let cancelled () = incr count; !count > polls in
  let control = Search_control.start { Search_control.default with max_steps = steps; cancelled } in
  let proved =
    try Result.is_ok (check_document ~control Fixture.theory ("theory IproverChoices where\n" ^ preamble ^ body))
    with Search_control.Cancelled -> false in
  (proved, !count > polls)

let () =
  run "universal equivalences are used forwards" (fun () ->
      (* Each equivalence is two implications, so [Q I] and then [R I]
         follow from [P I] one step each, where the equivalences whole
         were instantiated and their implications then applied as choices,
         behind every list rule in scope. *)
      within "transitivity of quantified equivalences" 200 {|
lemma quantified_trans:
  fixes P Q R : α → prop
  assumes first: ∀I. P I ⇔ Q I
      and second: ∀I. Q I ⇔ R I
    shows ∀I. P I ⇔ R I
  using first second
  by iprover
|};
      within "the transitivity case of an induction on permutations" 200 {|
lemma permutation_trans:
  fixes A : list α → β → prop
  assumes p: permutation xs ys
      and first: ∀I. A xs I ⇔ A ys I
      and q: permutation ys zs
      and second: ∀I. A ys I ⇔ A zs I
    shows ∀I. A xs I ⇔ A zs I
  using p first q second
  by iprover
|};
      within "an equivalence under an antecedent" 200 {|
lemma guarded_trans:
  fixes P Q R : α → prop
  assumes first: ∀I. G I ⇒ (P I ⇔ Q I)
      and second: ∀I. Q I ⇔ R I
      and guard: G a
    shows P a ⇔ R a
  using first second guard
  by iprover
|};
      within "an equivalence still closes its own instance whole" 50 {|
lemma whole:
  fixes P Q : α → prop
  assumes same: ∀I. P I ⇔ Q I
    shows P a ⇔ Q a
  using same
  by iprover
|};
      (* Directed, [∀p. L (d p) ⇒ p] would conclude every goal, instantiated
         with the goal itself, and the search would feed itself ever larger
         goals; the equivalence stays whole instead. *)
      within "an equivalence with a variable side stays whole" 1000 {|
lemma inverse_unique:
  fixes L : α → prop
  assumes injective: ∀a b. L a = L b ⇒ a = b
    shows ∀d d' : prop → α. (∀p. L (d p) ⇔ p) ∧ (∀p. L (d' p) ⇔ p) ⇒ d = d'
  by (auto intro: injective)
|});
  run "an assumed elimination rule is opened at once" (fun () ->
      (* The fact an [obtains] theorem states is a disjunction of
         existentials, taken apart as one: the continuation of the
         [obtain], which concludes the goal whatever its witness, was taken
         first and its antecedents searched for to the full depth. *)
      within "obtain from an elimination fact" 200 {|
lemma obtain_elimination:
  fixes P Q : α → prop
  assumes fact: ∀thesis. (∀x. P x ⇒ Q x ⇒ thesis) ⇒ thesis
  shows ∃y. Q y
proof -
  obtain y where P y and Q y
    using fact
    by iprover
  then show ?thesis
    by iprover
qed
|};
      within "obtain from two cases" 300 {|
lemma obtain_cases:
  fixes P Q : α → prop
  assumes fact: ∀thesis. (∀x. P x ⇒ thesis) ⇒ (∀x. Q x ⇒ thesis) ⇒ thesis
  shows ∃y. P y ∨ Q y
  using fact
  by iprover
|};
      within "obtain members from an elimination fact" 300 {|
lemma obtain_members:
  fixes R : α → α → prop
  assumes fact: ∀thesis. (∀x y. x ∈ xs ⇒ y ∈ xs ⇒ R x y ⇒ f x = f y ⇒ thesis) ⇒ thesis
  shows ∃x y. x ∈ xs ∧ R x y ∧ f x = f y
proof -
  obtain x y where x ∈ xs and R x y and f x = f y
    using fact
    by iprover
  then show ?thesis
    by iprover
qed
|};
      within "a thesis with no case is falsity" 50 {|
lemma no_case:
  fixes P : prop
  assumes fact: ∀thesis. thesis
  shows P
  using fact
  by iprover
|});
  run "a universal concluding its own variable is instantiated once" (fun () ->
      (* [∀p. lift (f p) ⇔ p] is used as its two directions, and [∀p. lift
         (f p) ⇒ p] concludes whatever its match makes [p].  Beside [lift
         (f U)], for [U] that direction itself, the match made the
         consequent [U], whose instance met [lift (f U)] again, without end
         and without charging a search step, until the memory ran out. *)
      let proved, cancelled = bounded ~steps:20_000 ~polls:1_000_000 {|
lemma functions_reflecting_alike:
  fixes lift : β → prop
  assumes injective: ∀a b. (lift a ⇔ lift b) ⇒ a = b
    shows ∀f g : prop → β. (∀p. lift (f p) ⇔ p) ∧ (∀p. lift (g p) ⇔ p) ⇒ f = g
  using injective
  by auto
|} in
      check "functions reflecting alike: proved" (proved && not cancelled);
      let proved, cancelled = bounded ~steps:5_000 ~polls:1_000_000 {|
lemma reflected_self:
  fixes lift : β → prop
  assumes reflect: ∀p. lift (g p) ⇒ p
      and self: lift (g (∀p. lift (g p) ⇒ p))
    shows Q
  using reflect self
  by iprover
|} in
      check "an unprovable goal: refused within the step budget" (not proved && not cancelled));
  run "the goal's own premises come before the theory's rules" (fun () ->
      (* Two instances of the chained premise and a substitution prove
         uniqueness; behind every membership rule of the list theory, the
         second instance was reached only after every pair of them. *)
      within "uniqueness from a chained premise" 300 {|
lemma unique_member:
  fixes R : α → prop
  assumes unique: ∀q. q ∈ xs ⇒ R q ⇒ q = c
    shows ∀q q'. (q ∈ xs ∧ R q) ∧ q' ∈ xs ∧ R q' ⇒ q = q'
  using unique
  by iprover
|});
  finish ()
