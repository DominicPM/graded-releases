(** An operation reached through a class dictionary of a constructed type
    is the operation its own instance gives, whichever routes of superclass
    coercions the two take to the dictionaries they are built on.
    [tagged α ι] is functions from [ι] to [α] under pointwise arithmetic,
    whose multiplication and ring structures ask more of the indices than
    their additive ones do, as series in finitely many variables do: the
    ring's additive monoid then needs less than the ring's context, and its
    equation leaves a dictionary out.  Each of the fixture's statements
    reads back as the one that was checked, and an obtains continuation
    meets a superclass dictionary at the concrete one it stands for. *)
open Check

module Normed = Fixture.Make (struct let theories =
    ["Algebra.Module.Basic"; "Analysis.Normed.Basic"; "Analysis.Normed.Metric";
     "Arithmetic.Real.Addition"; "Arithmetic.Real.Basic"; "Arithmetic.Real.Classical";
     "Order.Apartness"; "Order.Linear"; "Sets.Set.Basic"; "Topology.Metric.ClosedBall"] end)

module Zero = Fixture.Make (struct let theories =
    ["Algebra.Characteristic.Zero"; "Algebra.Field.Basic"; "Algebra.Field.CharacteristicZero"; "Algebra.Group.Basic";
     "Algebra.Monoid"; "Algebra.Ring.Basic"; "Algebra.Semiring"; "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Cast"] end)

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.Ring.Basic"; "Algebra.Semiring"; "Sets.Finite.Index";
     "Sets.Set.Basic"] end)

let preamble = {|theory DictionaryRoutes where
open Algebra.Group.Basic
open Algebra.Monoid
open Algebra.Ring.Basic
open Algebra.Semiring
open Sets.Finite.Index
open Sets.Set.Basic

type tagged α ι = {f : ι → α | ⊤} via entry

lemma tagged_represented:
  fixes f : ι → α
  shows ∃!P : tagged α ι. entry P = f
using tagged.range[of f]
by (unique; auto intro: tagged.injective)

specification of_entries : (ι → α) → tagged α ι where
  entry (of_entries f) = f
by (rule unique_function[of (λf : ι → α. λP : tagged α ι. entry P = f)];
  auto intro: tagged_represented)

declare of_entries.spec [simp]

lemma tagged_equality [simp]:
  fixes P Q : tagged α ι
  shows P = Q ⇔ entry P = entry Q
by (auto intro: tagged.injective)

instance zero α ⇒ zero (tagged α ι) where
  def zero_value : tagged α ι where
    zero_value = of_entries (λi. 0)
by truth

instance plus α ⇒ plus (tagged α ι) where
  def add : tagged α ι → tagged α ι → tagged α ι where
    add P Q = of_entries (λi. entry P i + entry Q i)
by truth

instance uminus α ⇒ uminus (tagged α ι) where
  def negate : tagged α ι → tagged α ι where
    negate P = of_entries (λi. -entry P i)
by truth

instance minus α ⇒ minus (tagged α ι) where
  def subtract : tagged α ι → tagged α ι → tagged α ι where
    subtract P Q = of_entries (λi. entry P i - entry Q i)
by truth

instance (finite_index ι, zero α, one α) ⇒ one (tagged α ι) where
  def one_value : tagged α ι where
    one_value = of_entries (λi. 1)
by truth

instance (finite_index ι, additive_comm_monoid α, times α) ⇒ times (tagged α ι) where
  def multiply : tagged α ι → tagged α ι → tagged α ι where
    multiply P Q = of_entries (λi. entry P i ⋅ entry Q i)
by truth

lemma entry_zero [simp]:
  fixes α : {zero}
  shows entry (0 : tagged α ι) i = 0
by (simp add: zero_tagged.unfoldings)

lemma entry_add [simp]:
  fixes α : {plus}
    and P Q : tagged α ι
  shows entry (P + Q) i = entry P i + entry Q i
by (simp add: plus_tagged.unfoldings)

lemma entry_negate [simp]:
  fixes α : {uminus}
    and P : tagged α ι
  shows entry (-P) i = -entry P i
by (simp add: uminus_tagged.unfoldings)

lemma entry_subtract [simp]:
  fixes α : {minus}
    and P Q : tagged α ι
  shows entry (P - Q) i = entry P i - entry Q i
by (simp add: minus_tagged.unfoldings)

lemma entry_one [simp]:
  fixes ι : {finite_index}
    and α : {zero, one}
  shows entry (1 : tagged α ι) i = 1
by (simp add: one_tagged.unfoldings)

lemma entry_multiply [simp]:
  fixes ι : {finite_index}
    and α : {additive_comm_monoid, times}
    and P Q : tagged α ι
  shows entry (P ⋅ Q) i = entry P i ⋅ entry Q i
by (simp add: times_tagged.unfoldings)

instance additive_monoid α ⇒ additive_monoid (tagged α ι) where
by (auto simp: additive_monoid.assoc)

instance additive_comm_monoid α ⇒ additive_comm_monoid (tagged α ι) where
by (auto simp: additive_comm_monoid.comm)

instance additive_group α ⇒ additive_group (tagged α ι) where
by (auto simp: subtraction)

instance additive_comm_group α ⇒ additive_comm_group (tagged α ι) where
by auto

instance (finite_index ι, semiring α) ⇒ multiplicative_monoid (tagged α ι) where
by (auto simp: multiplicative_monoid.assoc)

instance (finite_index ι, comm_semiring α) ⇒ multiplicative_comm_monoid (tagged α ι) where
by (auto simp: multiplicative_comm_monoid.comm)

instance (finite_index ι, semiring α) ⇒ semiring (tagged α ι) where
by (auto simp: semiring.left_distrib semiring.right_distrib)

instance (finite_index ι, comm_semiring α) ⇒ comm_semiring (tagged α ι) where
by auto

instance (finite_index ι, ring α) ⇒ ring (tagged α ι) where
by auto

instance (finite_index ι, comm_ring α) ⇒ comm_ring (tagged α ι) where
by auto

/// Closure under the ring operations, defined at every ring.
def closed : ring α ⇒ set α → prop where
  closed R = (0 ∈ R ∧ 1 ∈ R ∧ (∀x ∈ R. ∀y ∈ R. x + y ∈ R ∧ x ⋅ y ∈ R) ∧ (∀x ∈ R. -x ∈ R))
|}

let checked body = check_document Fixture.theory (preamble ^ body)

let () =
  run "assumption bridges superclass and concrete dictionaries in obtains continuations" (fun () ->
      check_ok "the real specialization" (check_document Normed.theory {|
theory NormedDictionaryRoutes where
open Algebra.Module.Basic
open Analysis.Normed.Basic
open Analysis.Normed.Metric
open Arithmetic.Real.Addition
open Arithmetic.Real.Basic
open Arithmetic.Real.Classical
open Order.Apartness
open Order.Linear
open Sets.Set.Basic
open Topology.Metric.ClosedBall

context NormedSpace where
  lemma zero_ball_private:
    assumes member: c ∈ V
    obtains R where 0 ≤ R and c ∈ closed_ball distance c R
  proof -
    have inside: c ∈ closed_ball distance c 0
      by (simp only: closed_ball.def in_collect distance_self[OF member]; rule le_refl)
    show thesis
      by (iprover only: that inside le_refl)
  qed
end

locale RealNormedPrivate = Target: NormedSpace V plus z act N +
    fixes V : set β
      and plus : β → β → β
      and z : β
      and act : ℝ → β → β
      and N : β → ℝ
where
  lemma (at grade C) zero_ball_real_private:
    assumes member: c ∈ V
    obtains R where 0 ≤ R and c ∈ closed_ball Target.distance c R
    by (rule Target.zero_ball_private[OF member]; assumption)

  lemma (at grade C) zero_ball_real_exists:
    assumes member: c ∈ V
      shows ∃R. 0 ≤ R ∧ c ∈ closed_ball Target.distance c R
  proof -
    obtain R where nonnegative: 0 ≤ R and inside: c ∈ closed_ball Target.distance c R
      by (rule Target.zero_ball_private[OF member])
    show ?thesis
      by assumption
  qed
end
|}));
  run "assumption closes a side goal of a field law in a characteristic-zero field" (fun () ->
      (* The cast and its nonvanishing are stated over the semiring and the
         characteristic-zero class, the side goal of the field law over the
         field class: the one fact has several superclass spellings. *)
      check_ok "premises, chained facts and the field method" (check_document Zero.theory {|
theory CharacteristicZeroRoutes where
open Algebra.Characteristic.Zero
open Algebra.Field.Basic
open Algebra.Field.CharacteristicZero
open Algebra.Group.Basic
open Algebra.Monoid
open Algebra.Ring.Basic
open Algebra.Semiring
open Arithmetic.Natural.Basic
open Arithmetic.Natural.Cast

lemma cancel:
    fixes γ : {field}
      and s o w : γ
  assumes w ≠ 0
    shows w ⋅ (s / (w ⋅ o)) = s / o
by (field; assumption)

context includes Arithmetic.Natural.Cast.Notation where
  lemma from_premise:
      fixes γ : {characteristic_zero_field}
        and a : ℕ
        and s o : γ
    assumes (↑a : γ) ≠ 0
      shows ↑a ⋅ (s / (↑a ⋅ o)) = s / o
  by (rule cancel; assumption)

  lemma from_premise_by_field:
      fixes γ : {characteristic_zero_field}
        and a : ℕ
        and s o : γ
    assumes (↑a : γ) ≠ 0
      shows ↑a ⋅ (s / (↑a ⋅ o)) = s / o
  by (field; assumption)

  lemma from_semiring_fact:
      fixes γ : {characteristic_zero_field}
        and a : ℕ
        and s o : γ
    assumes a ≠ 0
      shows ↑a ⋅ (s / (↑a ⋅ o)) = s / o
  proof -
    have nonzero: (↑a : γ) ≠ 0
      using assms by simp
    show ?thesis
      using nonzero by (rule cancel; assumption)
  qed
end
|}));
  run "statement validation respects checked dictionary coherence" (fun () ->
      let document = success (checked "") in
      let syntax = Graded.Theory.syntax document.theory in
      let reread (result : Graded.Theory_document.result) theorem =
        let fixed = Graded.Kernel.context theorem in
        let options = {(Graded.Printer.options syntax) with fixed} in
        let scope = Graded.Theory.scope result.theory in
        let original = Graded.Kernel.conclusion theorem in
        let shown = Graded.Printer.Round_trip.string_of_term_in options scope original in
        let parsed = Graded.Parser.parse_prop syntax ~scope ~fixed shown in
        original, parsed in
      let changed = List.filter_map (fun (result : Graded.Theory_document.result) ->
          match result.theorem with
          | None -> None
          | Some theorem ->
              let original, parsed = reread result theorem in
              if Graded.Kernel.alpha_equal original parsed then None else Some (original, parsed)) document.results in
      check "the fixture exercises a non-alpha-equivalent superclass/instance readback" (changed <> []);
      List.iter (fun (original, parsed) ->
          check "only dictionary coherence explains the different reading"
            (Graded.Dictionary.equal_up_to_coherence syntax original parsed);
          check "coherence does not equate a different logical statement"
            (not (Graded.Dictionary.equal_up_to_coherence syntax original (Graded.Syntax.make_negation parsed)));
          let dictionaries = List.filter (fun variable ->
              Graded.Dictionary.class_of syntax (Graded.Kernel.type_of variable) <> None)
              (Graded.Kernel.free_variables parsed) in
          match dictionaries with
          | [] -> check "the coherence fixture retains its source dictionaries" false
          | dictionary :: _ ->
              let fresh = Graded.Kernel.make_variable ("different_dictionary", Graded.Kernel.type_of dictionary) in
              let altered = Graded.Kernel.substitute [fresh, Graded.Kernel.to_variable dictionary] parsed in
              check "independent dictionary leaves remain different"
                (not (Graded.Dictionary.equal_up_to_coherence syntax original altered))) changed;
      let report = Graded.Statement_round_trip.check document in
      check_eq "all checked instance statements validate" ~show:(String.concat "; ") [] report.failures);
  finish ()
