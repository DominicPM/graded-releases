(** A registered certified search closes only goals its claim rules match,
    and only through a certificate the registered checker accepts. *)
open Graded
open Check

module Integers = Fixture.Make (struct
  let theories = ["Algebra.Monoid"; "Algebra.Ring.Basic"; "Algebra.Semiring"; "Arithmetic.Integer.Basic";
                  "Arithmetic.Integer.Equality"; "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Basic";
                  "Data.Boolean.Basic"; "Data.Nat.Equality"; "Foundations.DecidableEquality"]
end)

module Fixture = Fixture.Make (struct let theories = ["Data.Boolean.Basic"] end)

let definitions = {|theory SearchFixture where
open import Data.Boolean.Basic

/// The proposition a Boolean problem denotes.
def denotes : bool → prop where
  denotes p = lift p

/// A certificate accepts only a true problem and a true witness.
def accepts : bool → bool → prop where
  accepts p c = lift (p && c)

/// Accepted certificates prove their problems.
lemma accepts_sound:
  shows ∀p c. accepts p c ⇒ denotes p
by (intro; cases p; cases c; auto simp: accepts.def denotes.def)

/// A search proposing the witness true.
def propose : bool → bool where
  propose p = True

/// A search proposing the witness false, which the checker refuses.
def mislead : bool → bool where
  mislead p = False

/// A denoted problem holds.
lemma claim_holds:
  shows ∀p. denotes p ⇒ lift p
by (auto simp: denotes.def)

/// A rule that leaves its problem unfixed by its conclusion.
lemma claim_loose:
  shows ∀p. denotes p ⇒ ⊤
by auto

/// Booleans decided by proposing a witness.
reflection booleans : bool by certify where {
  checker = accepts,
  interpretation = denotes,
  soundness = accepts_sound,
  term search = propose,
  fact claim = claim_holds,
  fact claim_loose = claim_loose
}

/// Booleans whose search proposes a refused witness.
reflection misled : bool → bool by certify where {
  checker = accepts,
  interpretation = denotes,
  soundness = accepts_sound,
  term search = mislead,
  fact claim = claim_holds
}

/// The same checker under another handler.
reflection foreign : bool by fixture where {
  checker = accepts,
  interpretation = denotes,
  soundness = accepts_sound,
  term search = propose
}

/// Decide a Boolean claim.
method decide = certify booleans
|}

let check text = check_document Fixture.theory (definitions ^ text)
let refuses name expected text = match check text with
  | Ok _ -> Check.check (name ^ ": the proof was accepted") false
  | Error diagnostic ->
      Check.check (name ^ ": " ^ diagnostic.Diagnostic.message) (contains diagnostic.Diagnostic.message expected)


let () =
  run "an unaccepted certificate proves nothing" (fun () ->
      refuses "a false claim is refused by the checker" "computes to false" {|
/// Not provable.
lemma false_holds:
  shows lift False
by (certify booleans)
|};
      refuses "a misleading search is refused by the checker" "computes to false" {|
/// Provable, but not with the witness proposed.
lemma true_misled:
  shows lift True
by (certify misled)
|};
      refuses "a goal no claim matches is refused" "no registered claim" {|
/// Not a claim of the registration.
lemma unrelated:
  shows True = True
by (certify booleans)
|});

  run "a checker computes a hidden definition by the equations its registration exports" (fun () ->
      let owner = check_document Integers.theory {|theory MixOwner where
open import Arithmetic.Integer.Basic

/// The symmetric combination $a b + a + b$ of two integers.
def mix : ℤ → ℤ → ℤ where
  mix a b = a ⋅ b + a + b
|} |> success in
      (* The registration's theory sees the definition of [mix]; its client
         sees only the symmetry of [mix], a permutative simplification rule
         that is no way to compute, and the integer pairs the checker
         computes with. The registration exports the definition its checker
         reaches, with or without naming it. *)
      let laws equations = check_document ~imports:[owner.theory] Integers.theory ({|theory MixLaws where
open import Algebra.Monoid
open import Algebra.Ring.Basic
open import Algebra.Semiring
open import Arithmetic.Integer.Basic
open import Arithmetic.Integer.Equality
import Arithmetic.Natural.Addition
open import Data.Boolean.Basic
open import Foundations.DecidableEquality
import MixOwner

/// The combination is symmetric.
lemma mix_comm [simp]:
  shows MixOwner.mix a b = MixOwner.mix b a
by (simp add: MixOwner.mix.def; ring)

/// Every integer problem is denoted.
def denotes : ℤ → prop where
  denotes p = ⊤

/// A certificate is accepted when it combines with the problem to minus nine.
def accepts : ℤ → ℤ → prop where
  accepts p c = lift (MixOwner.mix p c == integer (0, 9))

/// Accepted certificates prove their problems.
lemma accepts_sound:
  shows ∀p c. accepts p c ⇒ denotes p
by (auto simp: denotes.def)

/// Propose minus three, as an unnormalised pair.
def propose : ℤ → ℤ where
  propose p = integer (1, 4)

/// Integers decided by proposing a witness.
reflection mixing : ℤ by certify where {
  checker = accepts,
  interpretation = denotes,
  soundness = accepts_sound,
  term search = propose|} ^ equations ^ {|
}
|}) |> success in
      let client (laws : Theory_document.checked) = check_document ~imports:[laws.theory] Integers.theory {|theory MixClient where
open import Arithmetic.Integer.Basic
import Arithmetic.Integer.Equality
import Arithmetic.Natural.Addition
import Arithmetic.Natural.Basic
import Data.Boolean.Basic
import Data.Nat.Equality
open import MixLaws

/// Three, as an unnormalised pair, is accepted with minus three.
lemma accepted:
  shows denotes (integer (5, 2))
by (certify (limit 20000) mixing)
|} in
      Check.check_ok "the definition the checker reaches is exported and computes it"
        (client (laws ""));
      Check.check_ok "naming the exported definition again changes nothing"
        (client (laws ",\n  equations = (MixOwner.mix.def)")));

  run "a problem is computed before the checker sees it" (fun () ->
      (* The goal writes its problem by [wrapped], whose value the checker
         could compute only through [flip], a definition of a theory the
         registration's theory does not import. The problem is computed
         first, with every equation the ancestry gives, as [compute] does,
         so that the checker sees only its value [True]. *)
      let hidden = check_document Fixture.theory {|theory Hidden where
open import Data.Boolean.Basic

/// Negation, under another name.
def flip : bool → bool where
  flip b = notb b
|} |> success in
      let wrapper = check_document ~imports:[hidden.theory] Fixture.theory {|theory Wrapper where
open import Data.Boolean.Basic
import Hidden

/// Negation, through a hidden definition.
def wrapped : bool → bool where
  wrapped b = Hidden.flip b
|} |> success in
      let header = "open import Data.Boolean.Basic\n" in
      let at = String.length "theory SearchFixture where\n" in
      assert (String.sub definitions at (String.length header) = header);
      let importing = String.sub definitions 0 (at + String.length header) ^ "import Wrapper\n"
          ^ String.sub definitions (at + String.length header) (String.length definitions - at - String.length header) in
      Check.check_ok "the problem is computed through a definition the checker cannot see"
        (check_document ~imports:[wrapper.theory] Fixture.theory (importing ^ {|
/// The truth of a negated falsehood.
lemma flipped_holds:
  shows lift (Wrapper.wrapped False)
by (certify booleans)
|})));

  run "a claim's dictionary that only its problem uses is resolved" (fun () ->
      (* [claim_reflexive] is stated at any type with an equality test,
         whose dictionary only the premise's problem [x == x] uses: the
         match with the goal fixes the type, ℕ, and class inference its
         dictionary. *)
      Check.check_ok "a class-constrained claim matches a goal at an instance"
        (check_document Integers.theory {|theory Reflexive where
open import Arithmetic.Natural.Basic
open import Data.Boolean.Basic
open import Data.Nat.Equality
open import Foundations.DecidableEquality

/// The proposition a Boolean problem denotes.
def denotes : bool → prop where
  denotes p = lift p

/// A certificate accepts only a true problem and a true witness.
def accepts : bool → bool → prop where
  accepts p c = lift (p && c)

/// Accepted certificates prove their problems.
lemma accepts_sound:
  shows ∀p c. accepts p c ⇒ denotes p
by (intro; cases p; cases c; auto simp: accepts.def denotes.def)

/// A search proposing the witness true.
def propose : bool → bool where
  propose p = True

/// An element its test finds equal to itself is equal to itself.
lemma claim_reflexive:
    fixes κ : {eq}
  shows ∀(x : κ). denotes (x == x) ⇒ x = x
by auto

/// Equalities decided by their Boolean tests.
reflection equalities : bool by certify where {
  checker = accepts,
  interpretation = denotes,
  soundness = accepts_sound,
  term search = propose,
  fact claim = claim_reflexive
}

/// Zero is zero, by its test.
lemma zero_reflexive:
  shows (Zero : ℕ) = Zero
by (certify equalities)
|}));

  run "only certify registrations are used" (fun () ->
      refuses "another handler is refused" "not by certify" {|
/// The truth of true, through the wrong handler.
lemma true_foreign:
  shows lift True
by (certify foreign)
|};
      refuses "an unregistered name is refused" "not a registered reflection" {|
/// No such registration.
lemma true_missing:
  shows lift True
by (certify missing)
|});

  run "a call gives a search's options their values" (fun () ->
      let options = {|theory SearchOptions where

/// A certificate is accepted when it is the problem.
def matches : ℕ → ℕ → prop where
  matches p c = (c = p)

/// Every natural number is itself.
def itself : ℕ → prop where
  itself p = (p = p)

/// An accepted certificate proves its problem.
lemma matches_sound:
  shows ∀p c. matches p c ⇒ itself p
by (simp add: itself.def)

/// A search proposing the value of its option, whatever the problem.
def guess : ℕ → ℕ → ℕ where
  guess k p = k

/// Natural numbers decided by a guess, three unless the call says otherwise.
reflection guesses : ℕ by certify where {
  checker = matches,
  interpretation = itself,
  soundness = matches_sound,
  term search = guess,
  term option_guess = (3 : ℕ)
}

/// Decide by a guess.
method guessed = certify guesses
|} in
      let checked text = check_document Integers.theory (options ^ text) in
      let proves name text = match checked text with
        | Ok _ -> ()
        | Error diagnostic -> Check.check (name ^ ": " ^ diagnostic.Diagnostic.message) false in
      let refuses name expected text = match checked text with
        | Ok _ -> Check.check (name ^ ": the proof was accepted") false
        | Error diagnostic ->
            Check.check (name ^ ": " ^ diagnostic.Diagnostic.message)
              (contains diagnostic.Diagnostic.message expected) in
      proves "an option keeps its default" {|
/// Three, by the default guess.
lemma three:
  shows itself 3
by (certify guesses)
|};
      refuses "the default is the search's value" "computes to false" {|
/// Five, which the default guess misses.
lemma five:
  shows itself 5
by (certify guesses)
|};
      proves "a call gives an option its value" {|
/// Five, by a guess of five.
lemma five:
  shows itself 5
by (certify (guess 5) guesses)
|};
      proves "a macro passes an option to its script" {|
/// Five, by the macro with a guess of five.
lemma five:
  shows itself 5
by (guessed (guess 5))
|};
      refuses "an option no registration declares is refused" "declares no option depth" {|
/// Five, with an option the registration lacks.
lemma five:
  shows itself 5
by (certify (depth 5) guesses)
|});

  run "a rational programme is decided without the characteristic-zero instances imported" (fun () ->
      (* The fractions of the plan and the search's arithmetic reach ℚ's
         operations through its linear ordered field, whose characteristic-
         zero superclass is an instance no import here makes visible. The
         certificate the search computes, and the checker's computation, must
         still write those dictionaries as ℚ's own instances, or the search's
         value is left stuck on a case analysis the checker cannot read. *)
      let text = {|theory Diet where
open import Algebra.LinearInequalities.Sparse.Basic
open import Algebra.Pointwise.Basic
import Arithmetic.Natural.Addition
open import Arithmetic.Rational.Basic
import Arithmetic.Rational.Order
open import Data.List.Basic
import Data.Nat.Equality
open import Function.Update
open import Optimisation.Basic
open import Optimisation.Linear.Model
open import Optimisation.Linear.Reflection

/// Two foods meeting two nutrient requirements at least cost.
def diet : programme ℕ ℚ where
  diet =
    Programme
      [at_least [(0, 1); (1, 2)] 4;
       at_least [(0, 3); (1, 1)] 6;
       at_least [(0, 1)] 0;
       at_least [(1, 1)] 0]
      [(0, 2); (1, 3)] Minimise

/// The cheapest diet.
def plan : ℕ → ℚ where
  plan = (0 : ℕ → ℚ)(0 := 8 / 5)(1 := 6 / 5)

/// The cheapest diet is optimal.
theorem plan_optimal:
  shows optimal (problem diet) plan
by lp
|} in
      match Library_fixture.load_with (Graded.Foundation.create (Graded.Bootstrap.create ())) "Diet" text with
      | _, entry ->
          (* The native provider of the linear programming search, current
             in this build, proposes the certificate the kernel accepts, so
             no slower route is reported. *)
          let warnings = match entry.checked with
            | Some checked -> List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
            | None -> Check.check "the theory's commands are reported" false; [] in
          List.iter (fun (warning : Diagnostic.t) ->
              Check.check ("the native search is used: " ^ warning.message) (warning.code <> Diagnostic.Proof_fallback))
            warnings
      | exception Failure message -> Check.check ("the programme is decided: " ^ message) false);

  run "a claim about the denotation of an expression reifies an ordinary term" (fun () ->
      (* A test expression language over the integers: a claim rule states
         an equation of two denotations, and the goal states an equation of
         two ordinary terms. Reification reads each term as an expression
         through the denotation's meanings, numbering the atoms the two
         share, builds the environment of those atoms, and proves the
         denotations equal to the terms; the checker then decides the
         equality of the two expressions. *)
      let language = {|theory Reified where
open import Algebra.Group.Basic
open import Algebra.Monoid
open import Algebra.Ring.Basic
open import Algebra.Semiring
open import Arithmetic.Integer.Basic
open import Arithmetic.Natural.Basic
open import Data.Boolean.Basic

/// Environments of integer atoms.
data atoms = Empty | Extend ℤ atoms

/// The atom at a position, zero past the end.
fun lookup : atoms → ℕ → ℤ where
  lookup Empty i = 0 |
  lookup (Extend x rest) Zero = x |
  lookup (Extend x rest) (Suc i) = lookup rest i

/// Integer expressions over numbered atoms.
data expr = Const ℤ | Var ℕ | Add expr expr | Mul expr expr | Neg expr

/// The value of an expression in an environment.
fun denote : expr → atoms → ℤ where
  denote (Const c) env = c |
  denote (Var i) env = lookup env i |
  denote (Add a b) env = denote a env + denote b env |
  denote (Mul a b) env = denote a env ⋅ denote b env |
  denote (Neg a) env = -(denote a env)

/// Two expressions with the same value everywhere.
fun same : expr × expr → prop where
  same (e, f) = (∀env. denote e env = denote f env)

/// A pair of expressions is accepted when they are equal.
fun identical : expr × expr → bool → prop where
  identical (e, f) c = (e = f)

/// Equal expressions have the same values.
lemma identical_sound:
  shows ∀p c. identical p c ⇒ same p
by (intro; cases p; auto)

/// Any certificate will do.
def propose : expr × expr → bool where
  propose p = True

/// Expressions with the same values have the same value in an environment.
lemma claim_values:
  shows ∀e f env. same (e, f) ⇒ denote e env = denote f env
by auto

/// The meaning of an atom.
lemma denote_var:
  shows ∀i env. denote (Var i) env = lookup env i
by auto

/// The meaning of a sum.
lemma denote_add:
  shows ∀a b env. denote (Add a b) env = denote a env + denote b env
by auto

/// A claim about an environment that a goal gives.
lemma claim_given:
  shows ∀e f env. same (e, f) ⇒ (denote e env = denote f env ∧ lookup env 0 = lookup env 0)
by auto

/// Lists of hypotheses, each an equation of two expressions.
data hypotheses = Done | Hypothesis expr expr hypotheses

/// The hypotheses all hold in an environment.
fun hold : hypotheses → atoms → prop where
  hold Done env = ⊤ |
  hold (Hypothesis a b rest) env = (denote a env = denote b env ∧ hold rest env)

/// An equation that follows from hypotheses wherever they hold.
fun follows : hypotheses × expr × expr → prop where
  follows (h, e, f) = (∀env. hold h env ⇒ denote e env = denote f env)

/// An equation is accepted when it is the first hypothesis, or, with none,
/// when its sides are the same expression.
fun first : hypotheses × expr × expr → bool → prop where
  first (Done, e, f) c = (e = f) |
  first (Hypothesis a b rest, e, f) c = (a = e ∧ b = f)

/// Accepted equations follow from their hypotheses.
lemma first_sound:
  shows ∀p c. first p c ⇒ follows p
proof
  fix p : hypotheses × expr × expr
    and c : bool
  obtain h e f where problem: p = (h, e, f)
    by (cases p; auto)
  show first p c ⇒ follows p
    using problem
    by (cases h; auto)
qed

/// Any certificate will do.
def propose_any : hypotheses × expr × expr → bool where
  propose_any p = True

/// One claim for every number of hypotheses.
lemma claim_hypotheses:
  shows ∀h e f env. follows (h, e, f) ⇒ hold h env ⇒ denote e env = denote f env
by auto

/// Twice an integer.
def twice : ℤ → ℤ where
  twice x = x + x

/// Stacks of any type, whose constructors are polymorphic.
data stack α = Bottom | Push α (stack α)

|} in
      let expressions = {|
/// Equal integer expressions, read from ordinary terms by the denotation's
/// own equations.
reflection expressions : expr × expr by certify where {
  checker = identical,
  interpretation = same,
  soundness = identical_sound,
  term search = propose,
  term reify = denote,
  term environment_empty = Empty,
  term environment_extend = Extend,
  fact claim = claim_values
}

|} in
      let sums = {|
/// Sums and atoms alone, read by named meanings.
reflection sums : expr × expr by certify where {
  checker = identical,
  interpretation = same,
  soundness = identical_sound,
  term search = propose,
  term reify = denote,
  term environment_empty = Empty,
  term environment_extend = Extend,
  fact meaning_var = denote_var,
  fact meaning_add = denote_add,
  fact claim = claim_values
}

|} in
      let unbuilt = {|
/// An environment the claim leaves open, with nothing to build it from.
reflection unbuilt : expr × expr by certify where {
  checker = identical,
  interpretation = same,
  soundness = identical_sound,
  term search = propose,
  term reify = denote,
  fact claim = claim_values
}

|} in
      let given = {|
/// Atoms looked up in an environment the goal gives.
reflection given : expr × expr by certify where {
  checker = identical,
  interpretation = same,
  soundness = identical_sound,
  term search = propose,
  term reify = denote,
  term environment_empty = Empty,
  term environment_extend = Extend,
  fact claim = claim_given
}
|} in
      let hypotheses = {|
/// Equations that follow from their first hypothesis, read from the goal's
/// premises and chained facts.
reflection hypotheses : hypotheses × expr × expr by certify where {
  checker = first,
  interpretation = follows,
  soundness = first_sound,
  term search = propose_any,
  term reify = denote,
  term reify_hypotheses = hold,
  term environment_empty = Empty,
  term environment_extend = Extend,
  fact claim = claim_hypotheses
}

|} in
      let polymorphic = {|
/// Environment constructors registered at a type variable.
reflection polymorphic : expr × expr by certify where {
  checker = identical,
  interpretation = same,
  soundness = identical_sound,
  term search = propose,
  term reify = denote,
  term environment_empty = Bottom,
  term environment_extend = Push,
  fact claim = claim_values
}

|} in
      let checked text = check_document Integers.theory (language ^ text) in
      let proves name text = match checked text with
        | Ok _ -> ()
        | Error diagnostic -> Check.check (name ^ ": " ^ diagnostic.Diagnostic.message) false in
      let refuses name expected text = match checked text with
        | Ok _ -> Check.check (name ^ ": the proof was accepted") false
        | Error diagnostic ->
            Check.check (name ^ ": " ^ diagnostic.Diagnostic.message) (contains diagnostic.Diagnostic.message expected) in
      proves "an equation of two ordinary terms is read as denotations" (expressions ^ {|
/// Both sides read as the same expression over the atoms x, y and z.
lemma read:
  fixes x y z : ℤ
  shows x ⋅ y + -(z + 3) = x ⋅ y + -(z + 3)
by (certify expressions)
|});
      proves "a closed term and a repeated atom are read" (expressions ^ {|
/// A constant and an atom met twice.
lemma repeated:
  fixes x : ℤ
  shows x + x ⋅ (2 + 5) = x + x ⋅ (2 + 5)
by (certify expressions)
|});
      refuses "two terms read as different expressions are refused by the checker" "did not reduce to true" (expressions ^ {|
/// True, but not as an equality of expressions.
lemma commuted:
  fixes x y : ℤ
  shows x + y = y + x
by (certify expressions)
|});
      proves "named meanings read sums and atoms" (sums ^ {|
/// A product is an atom of a syntax of sums.
lemma summed:
  fixes x y : ℤ
  shows x ⋅ y + y = x ⋅ y + y
by (certify sums)
|});
      refuses "an environment with nothing to build it is refused" "names no environment_empty" (unbuilt ^ {|
/// No environment can be built.
lemma open_environment:
  fixes x : ℤ
  shows x + 1 = x + 1
by (certify unbuilt)
|});
      proves "atoms are found in an environment the goal gives" (given ^ {|
/// The atoms of the given environment.
lemma looked_up:
  fixes x y : ℤ
  shows x + y ⋅ x = x + y ⋅ x ∧ lookup (Extend y (Extend x Empty)) 0 = lookup (Extend y (Extend x Empty)) 0
by (certify given)
|});
      proves "a defined function no meaning reads is unfolded" (expressions ^ {|
/// The definition of twice is read as a sum.
lemma doubled:
  fixes y : ℤ
  shows twice y = y + y
by (certify expressions)
|});
      proves "the premises of a goal are read as a list of hypotheses" (hypotheses ^ {|
/// One premise of the goal.
lemma premise:
  fixes x y z : ℤ
  shows x + y = z ⋅ 2 ⇒ x + y = z ⋅ 2
by (certify hypotheses)

/// Two premises of the goal.
lemma premises:
  fixes x y z : ℤ
  shows x + y = z ⋅ 2 ⇒ z = 3 ⇒ x + y = z ⋅ 2
by (certify hypotheses)

/// No premise.
lemma none:
  fixes x : ℤ
  shows x + 1 = x + 1
by (certify hypotheses)
|});
      proves "chained facts are read before the goal's premises" (hypotheses ^ {|
/// A chained fact, then a premise of the goal.
lemma chained:
    fixes x y z : ℤ
  assumes sum: x + y = z ⋅ 2
    shows z = 3 ⇒ x + y = z ⋅ 2
using sum
by (certify hypotheses)
|});
      proves "a chained fact a list of hypotheses cannot hold is left out" (hypotheses ^ {|
/// A chained fact that is no equation, then one that is.
lemma unread:
    fixes x y z : ℤ
  assumes apart: x ≠ z
      and sum: x + y = z ⋅ 2
    shows x + y = z ⋅ 2
using apart sum
by (certify hypotheses)
|});
      refuses "a conclusion that is not the first hypothesis is refused by the checker" "did not reduce to true" (hypotheses ^ {|
/// The second premise, not the first.
lemma second:
  fixes x z : ℤ
  shows x = 1 ⇒ z = 3 ⇒ z = 3
by (certify hypotheses)
|});
      refuses "polymorphic environment constructors are refused with their remedy" "it is polymorphic, so register it with a type annotation" (polymorphic ^ {|
/// The environment would be a stack, not the atoms the claim takes.
lemma stacked:
  fixes x : ℤ
  shows x + 1 = x + 1
by (certify polymorphic)
|});
      refuses "an atom outside a given environment is refused" "not an atom of the environment" (given ^ {|
/// The atom z is not in the environment.
lemma outside:
  fixes x y z : ℤ
  shows x + z = x + z ∧ lookup (Extend y (Extend x Empty)) 0 = lookup (Extend y (Extend x Empty)) 0
by (certify given)
|}));

  finish ()
