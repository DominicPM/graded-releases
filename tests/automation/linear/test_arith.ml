(* The arith method: linear arithmetic over ℕ, ℤ and ℚ by certified
   Fourier–Motzkin elimination. *)

open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.Numeral"; "Algebra.OrderedSemiring"; "Algebra.Ring.Basic";
     "Algebra.Ring.Ordered"; "Algebra.Semiring"; "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Algebra";
     "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Bounds"; "Arithmetic.Natural.Comparison";
     "Arithmetic.Natural.Decision"; "Arithmetic.Natural.Subtraction";
     "Arithmetic.Integer.Basic"; "Arithmetic.Integer.Order"; "Arithmetic.Rational.Basic"; "Arithmetic.Rational.Order";
     "Order.Linear"] end)

let theory = Fixture.theory

(* The constraint [Σ a x + constant ≥ 0] for Fourier–Motzkin elimination. *)
let elimination_constraint terms constant : Linear_form.constraint_ =
  { form = Linear_form.make (List.map (fun (v, a) -> (Linear_form.Variable.of_int v, Big_integer.of_int a)) terms)
        (Big_integer.of_int constant);
    strict = false }

(* The laws arith finds by registration, registered here as the library
   would register them. *)
let header = {|open Algebra.OrderedSemiring
open Algebra.Ring.Ordered
open Arithmetic.Integer.Basic
open Arithmetic.Integer.Order
open Arithmetic.Natural.Basic
open Arithmetic.Rational.Basic
open Arithmetic.Rational.Order
open Arithmetic.Natural.Subtraction
open Order.Linear

declare Order.Linear.trichotomy [algebra]
declare Arithmetic.Natural.Comparison.add_le_add_left [algebra]
declare Arithmetic.Natural.Comparison.less_iff_suc_le [algebra]
declare Arithmetic.Natural.Basic.zero_le [algebra]
declare Arithmetic.Natural.Subtraction.sub_add [algebra]
declare Algebra.OrderedSemiring.add_le_cancel_left [algebra]
|}

let check_lemmas ?(header = header) body =
  let control = Search_control.start Search_control.default in
  let result = check_document ~control theory ("theory ArithExamples where\n" ^ header ^ body ^ "\n") in
  (result, Search_control.used control)

let proves name body = let result, _ = check_lemmas body in check_ok name result

let refuses ?header name ~message body =
  match check_lemmas ?header body with
  | Error (diagnostic : Diagnostic.t), _ ->
      check (name ^ ": " ^ (Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message)
        ((Diagnostic.code_name diagnostic.code) = "proof.failed" && contains diagnostic.message message)
  | Ok _, _ -> check (name ^ " (accepted)") false

let within name ~steps body =
  let result, used = check_lemmas body in
  check_ok name result;
  check (Printf.sprintf "%s: %d steps, within %d" name used steps) (used <= steps)

let generated_first body =
  let attempted = ref false and replayed = ref false and exact = ref false in
  let control = Search_control.start {Search_control.default with trace = Some (fun event ->
      if event.Search_control.engine = "arith" &&
         event.message = "trying bounded generated LRA proposal" then attempted := true;
      if event.Search_control.engine = "arith" &&
         event.message = "generated LRA proposal replayed the original constraints" then replayed := true;
      if event.Search_control.engine = "arith exact" then exact := true)} in
  let result = check_document ~control theory
      ("theory ArithGeneratedFirst where\n" ^ header ^ body ^ "\n") in
  check_ok "the generated LRA proof checks" result;
  !attempted, !replayed, !exact

(* The simplifier writes [2 ^ (i + 40)] as [y + y] nested forty times over
   [y = 2 ^ i]: forty-one distinct nodes on the spine of [+], and a tree of
   2^40 leaves. *)
let doubling proof = {|lemma doubling:
  fixes i x : ℕ
  shows 2 ^ (i + 40) < x
by |} ^ proof

(* The doubling lemma proved by [proof] under a control that is cancelled
   at the poll after [polls], if given: its outcome, the polls made, the
   search steps used and the work charged. *)
let check_doubling ?polls proof =
  let calls = ref 0 in
  let cancelled () = incr calls; match polls with Some limit -> !calls > limit | None -> false in
  let control = Search_control.start {Search_control.default with cancelled} in
  let outcome, work = Work_budget.measured (fun () ->
      match check_document ~control theory ("theory ArithDoubling where\n" ^ header ^ doubling proof ^ "\n") with
      | Ok _ -> `Proved
      | Error (diagnostic : Diagnostic.t) -> `Refused (Diagnostic.code_name diagnostic.code)
      | exception Search_control.Cancelled -> `Cancelled) in
  outcome, !calls, Search_control.used control, work

let () =
  run "linear arithmetic over a shared term walks its graph and observes cancellation" (fun () ->
      let outcome, polls, steps, work = check_doubling "(simp; arith)" in
      measure "(simp; arith) on the doubling: %d search steps, %d units of work, %d polls" steps work polls;
      check (Printf.sprintf "arith refuses the doubling after %d units of work, a bound of its graph" work)
        (outcome = `Refused "proof.failed" && work < 5_000_000);
      let limit = polls / 2 in
      let outcome, calls, _, _ = check_doubling ~polls:limit "(simp; arith)" in
      check (Printf.sprintf "cancelled at poll %d of %d, the check stops at poll %d" (limit + 1) polls calls)
        (outcome = `Cancelled && calls <= limit + 2));
  run "the simplifier's splitting over a shared term costs its graph" (fun () ->
      let outcome, _, steps, work = check_doubling "auto" in
      measure "auto on the doubling: %d search steps, %d units of work" steps work;
      check (Printf.sprintf "auto ends after %d search steps and %d units of work, a bound of its graph" steps work)
        ((match outcome with `Refused _ -> true | `Proved | `Cancelled -> false) && work < 50_000_000));
  run "a generated LRA search past its allowance leaves the goal to exact elimination" (fun () ->
      let spins = ref 0 and exact = ref false in
      let module Spinning = Linear_simplex.Make (struct
        include Linear_lra_backend
        let rec propose_rational fuel variables atoms trail =
          incr spins;
          Solver_control.step ();
          propose_rational fuel variables atoms trail
      end) in
      let control = Search_control.start {Search_control.default with trace = Some (fun event ->
          if event.Search_control.engine = "arith exact" then exact := true)} in
      let opened = List.fold_left (fun theory namespace ->
          fst (Theory.apply theory (Command.Open (Ident.of_string namespace)))) theory
          ["Arithmetic.Rational.Basic"; "Arithmetic.Rational.Order"] in
      let syntax = Theory.syntax opened in
      let env = Theory.algebra opened ~control ~show:(Printer.string_of_term (Printer.options syntax)) in
      let target = Tactics.mk_goal ~bound:World.intuitionistic
          (Parser.parse_term syntax ~scope:(Theory.scope opened) "∀x y : ℚ. 1 ≤ x + y ⇒ x + y ≤ 0 ⇒ ⊥") in
      let limits : Linear_simplex.limits = {
        weights = {max_inputs = 16; max_variables = 8; max_terms = 64; max_weights = 16;
                   max_bits = 64; max_intermediate_bits = 129};
        fuel = 4; max_tableau_variables = 16; max_fill_terms = 128} in
      let charged = ref 0 and declined = ref true in
      let proposal ~variables ~inputs =
        let before = Search_control.used control in
        let candidate = Spinning.proposal ~control ~limits ~variables ~inputs in
        charged := !charged + Search_control.used control - before;
        declined := !declined && Option.is_none candidate;
        candidate in
      let theorem = match Linear_arithmetic.arithmetic_proposal_tactic proposal env [] target with
        | [], justify -> justify []
        | _ -> failwith "exact elimination left an obligation" in
      check "the search ran out of its allowance and made no proposal" (!spins > 0 && !declined);
      check (Printf.sprintf "the proof budget paid %d steps for %d charges of search" !charged !spins)
        (!charged < !spins);
      check "exact elimination took over" !exact;
      check "the exact goal is proved without further assumptions"
        (Kernel.hypotheses theorem = [] && Kernel.alpha_equal target.w (Kernel.conclusion theorem)));
  run "a case split searches each branch's linear facts once" (fun () ->
      (* Two disjunctions, neither side of the first closed by its linear
         facts alone: the root, each side of the first split, and each of
         the four sides of the second are searched, seven searches, not the
         nine of searching each open side again before splitting it. *)
      let searches = ref 0 in
      let control = Search_control.start {Search_control.default with trace = Some (fun event ->
          if event.Search_control.engine = "arith exact" then incr searches)} in
      let opened = List.fold_left (fun theory namespace ->
          fst (Theory.apply theory (Command.Open (Ident.of_string namespace)))) theory
          ["Arithmetic.Rational.Basic"; "Arithmetic.Rational.Order"] in
      let syntax = Theory.syntax opened in
      let env = Theory.algebra opened ~control ~show:(Printer.string_of_term (Printer.options syntax)) in
      let target = Tactics.mk_goal ~bound:World.intuitionistic
          (Parser.parse_term syntax ~scope:(Theory.scope opened)
             "∀x y : ℚ. (x = 0 ∨ x = 1) ⇒ (y = 0 ∨ y = 1) ⇒ x + y = 3 ⇒ ⊥") in
      let declined ~variables:_ ~inputs:_ = None in
      (match Linear_arithmetic.arithmetic_proposal_tactic declined env [] target with
       | [], justify -> ignore (justify [])
       | _ -> failwith "the case split left an obligation");
      check_eq "the linear searches" ~show:string_of_int 7 !searches);
  run "generated LRA certifies a proof from a premise simp has rewritten" (fun () ->
      proves "the rewritten premise rests on the original" {|lemma rewritten_premise:
  fixes x y : ℚ
  shows 0 + x ≤ y ⇒ y + 1 ≤ x ⇒ ⊥
by (intro; simp; arith)|});
  run "direct arith tries generated LRA before exact elimination" (fun () ->
      let attempted, replayed, exact = generated_first {|lemma generated_first:
  fixes x y : ℚ
  assumes lower: 1 ≤ x + y
      and upper: x + y ≤ 0
    shows ⊥
using lower upper
by arith|} in
      check "the complete prepared rational problem reached generated LRA" attempted;
      check "the generated rational weights were kernel replayed" replayed;
      check "the representative contradiction did not first depend on Fourier elimination"
        (not exact));
  run "a goal's bound variable is fresh for the hypotheses its proof rests on" (fun () ->
      (* The chained fact [v + v = 1] rests on [A t ∧ v + v = 1], whose
         [t] is free: the goal's bound [t] is another variable, introduced
         fresh for it, and generalised over a proof that still rests on
         that hypothesis. *)
      proves "a contradictory hypothesis under ∀" {|lemma contradiction_under_forall:
    fixes v t : ℕ
      and A B : ℕ → prop
  assumes A t ∧ v + v = 1
    shows ∀t. B t
using assms
by arith|};
      proves "a contradictory hypothesis under ∀ and ⇒" {|lemma contradiction_under_binders:
    fixes v t : ℕ
      and P Q : prop
      and A : ℕ → prop
      and B C : ℕ → ℕ → prop
  assumes A t ∧ v + v = 1
    shows (P ⇒ Q) ∧ (∀t rest. B t rest ⇒ C t rest)
using assms
by arith|};
      proves "a linear goal under ∀" {|lemma linear_under_forall:
    fixes v t : ℕ
      and A : ℕ → prop
  assumes A t ∧ v ≤ 3
    shows ∀t. t + v ≤ t + 3
using assms
by arith|};
      (* [¬A t] at the free [t] says nothing of [A] at the bound one. *)
      refuses "a held atom at the free variable" ~message:"found no linear arithmetic" {|lemma captured:
    fixes t : ℕ
      and A : ℕ → prop
  assumes ¬A t
    shows ∀t. A t ⇒ ⊥
using assms
by arith|});
  run "a goal's bound variable is fresh for the fixed variables of its context" (fun () ->
      (* The fixed [x] of the context is another variable than the goal's
         bound [x], whatever the body mentions: the generalisation over the
         bound one must not capture it. *)
      proves "a bound variable named like an unmentioned fixed one" {|lemma bound_fresh_for_context:
    fixes x : ℕ
    shows ∀x : ℕ. x ≤ x + 1
by arith|};
      proves "a bound variable named like a fixed one the hypotheses mention" {|lemma bound_fresh_for_hypothesis:
    fixes x y : ℕ
  assumes x ≤ y
    shows ∀x. x + y ≤ x + y + 1
using assms
by arith|};
      proves "an implication under the bound variable" {|lemma bound_fresh_under_implication:
    fixes x : ℕ
    shows ∀x : ℕ. x ≤ 3 ⇒ x ≤ 4
by arith|};
      refuses "the fixed variable is not the bound one" ~message:"found no" {|lemma bound_is_not_fixed:
    fixes x : ℕ
  assumes x ≤ 3
    shows ∀x : ℕ. x ≤ 3
using assms
by arith|});
  run "a refusal lists its facts and names the limit of a generated search that the problem reached" (fun () ->
      let variables = List.init 70 (fun at -> Printf.sprintf "x%d" at) in
      let chain = String.concat " ∧ " (List.init 69 (fun at -> Printf.sprintf "x%d ≤ x%d" at (at + 1))) in
      let lemma = Printf.sprintf "lemma long_chain:\n    fixes %s : ℚ\n  assumes %s\n    shows x69 ≤ x0\nusing assms\nby arith"
          (String.concat " " variables) chain in
      match check_lemmas lemma with
      | Error (diagnostic : Diagnostic.t), _ ->
          check ("the facts are listed: " ^ diagnostic.message)
            (contains diagnostic.message "found no contradiction among 70 linear facts (" &&
             contains diagnostic.message "; and 64 more)");
          check ("the limit reached is named outside any trace: " ^ diagnostic.message)
            (contains diagnostic.message
               "limits reached: the generated simplex was not tried: 70 variables exceed its limit of 64")
      | Ok _, _ -> check "a chain does not give its reverse" false);
  run "variables named like the method's own scaffolding are variables of the goal" (fun () ->
      proves "the names arith uses for its laws" {|lemma scaffolding:
    fixes arith_x arith_y arith_a arith_b arith_e arith_k arith_z arith_w : ℕ
  assumes arith_x ≤ arith_y
      and arith_a - arith_b ≤ arith_e
    shows arith_x + (arith_a - arith_b) ≤ arith_y + arith_e + arith_k + arith_z + arith_w
using assms
by arith|});
  run "the hypotheses are the chained facts and the goal's premises" (fun () ->
      refuses "an assumption not cited" ~message:"found no contradiction" {|lemma uncited:
    fixes x y : ℕ
  assumes x ≤ y
    shows x ≤ y + 1
by arith|});
  (* An ordered ring's order is linear but not decided, so a comparison
     cannot be refuted in its negation intuitionistically: a goal that is
     not a sum of the hypotheses is refused. *)
  run "a generic ordered ring, intuitionistically" (fun () ->
      refuses "not a sum" ~message:"found no contradiction" {|lemma wrong:
  fixes α : {linear_ordered_comm_ring}
    and r : α
  shows 0 ≤ r ⇒ 1 ≤ r
by arith|});
  run "false or out-of-reach goals are refused" (fun () ->
      refuses "unrelated" ~message:"found no contradiction" {|lemma wrong:
  fixes a b : ℕ
  shows a ≤ b
by arith|};
      refuses "truncation" ~message:"found no contradiction" {|lemma wrong:
  fixes a b : ℕ
  shows (a - b) + b = a
by arith|};
      refuses "dense" ~message:"found no contradiction" {|lemma wrong:
  fixes x y : ℚ
  shows x < y ⇒ y < x + 1 ⇒ ⊥
by arith|};
      refuses "non-linear" ~message:"found no contradiction" {|lemma square:
  fixes x : ℤ
  shows 0 ≤ x ⋅ x
by arith|};
      refuses "off by one" ~message:"found no contradiction" {|lemma wrong:
  fixes x y : ℕ
  shows x < y ⇒ x + 2 ≤ y
by arith|});
  (* auto closes a residue that follows linearly from its assumptions, and
     leaves one that does not. *)
  run "auto leaves a goal that does not follow linearly from its assumptions" (fun () ->
      (match check_lemmas {|lemma out_of_reach:
  fixes a b : ℕ
  assumes a ≤ b
    shows b ≤ a
using assms
by auto|} with
       | Error (diagnostic : Diagnostic.t), _ ->
           check ("a goal that does not follow is left: " ^ (Diagnostic.code_name diagnostic.code)) ((Diagnostic.code_name diagnostic.code) = "proof.incomplete")
       | Ok _, _ -> check "a goal that does not follow is left (accepted)" false));
  run "a missing law is named in the failure" (fun () ->
      (* The rationals are not discrete: no law, registered or not, gives
         x < y ⇔ x + 1 ≤ y, and the failure says which law was wanted. *)
      refuses "no laws" ~message:"ℚ has no law x < y ⇔ x + 1 ≤ y from the [algebra] laws visible here" {|lemma missing:
  fixes x y : ℚ
  shows x < y ⇒ x + 1 ≤ y
by arith|});
  run "search stays within a deterministic budget" (fun () ->
      (* Steps are charged deterministically, so these bounds do not depend
         on the load on the machine. *)
      within "chain" ~steps:5_000 {|lemma chain:
  fixes x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℕ
  shows x1 < x2 ⇒ x2 < x3 ⇒ x3 < x4 ⇒ x4 < x5 ⇒ x5 < x6 ⇒ x6 < x7 ⇒ x7 < x8 ⇒ x8 < x9 ⇒ x9 < x10 ⇒ x1 + 9 ≤ x10
by arith|};
      within "differences" ~steps:10_000 {|lemma differences:
  fixes a b c d : ℕ
  shows (a - b) + (c - d) ≤ a + c
by arith|});
  run "Fourier–Motzkin charges redundant pairs and propagates cancellation" (fun () ->
      let inputs = List.concat (List.init 500 (fun i ->
          let a = i + 1 in
          [ elimination_constraint [0, 1; 1, a] 0; elimination_constraint [0, -1; 1, -a] 0 ])) in
      let control = Search_control.start { Search_control.default with max_steps = 50000 } in
      check "satisfiable dense input exhausts the work budget"
        (match Fourier_motzkin.refute ~step:(fun () -> Search_control.step control) ~integer:false inputs with
         | _ -> false
         | exception Search_control.Resource_limit _ -> Search_control.used control = 50000);
      let calls = ref 0 in
      let control = Search_control.start { Search_control.default with
          cancelled = (fun () -> incr calls; !calls > 800) } in
      check "cancellation during pair generation is not ordinary failure"
        (match Fourier_motzkin.refute ~step:(fun () -> Search_control.step control) ~integer:false inputs with
         | _ -> false
         | exception Search_control.Cancelled -> true));
  run "Fourier–Motzkin caps distinct constraints while generating pairs" (fun () ->
      let inputs = List.init 20 (fun i ->
          elimination_constraint
            (if i < 10 then [0, 1; 1, (i + 1) * (i + 1); 2, 1]
             else [0, -1; 1, -((i - 9) * (i - 9) * (i - 9)); 2, -2]) 0) in
      let gave_up = function Fourier_motzkin.Gave_up _ -> true | Refuted _ | Exhausted -> false in
      let steps = ref 0 in
      check "a retained-constraint limit gives up"
        (gave_up (Fourier_motzkin.refute ~limit:20 ~step:(fun () -> incr steps) ~integer:false inputs));
      check "pair generation stops as soon as the retained cap is exceeded" (!steps < 600);
      check "the initial cap is enforced before processing all inputs"
        (let used = ref 0 in
         gave_up (Fourier_motzkin.refute ~limit:1 ~step:(fun () -> incr used) ~integer:false inputs)
         && !used = 2));
  (* A theory over [imports] with [body], loaded: "proved", or the refusal. *)
  let loaded name imports body =
    let text = "theory " ^ name ^ " where\n" ^ String.concat "" (List.map (fun i -> i ^ "\n") imports) ^ "\n" ^ body in
    match Library_fixture.load_with (Foundation.create (Bootstrap.create ())) name text with
    | _ -> "proved"
    | exception Failure message -> message in
  run "a comparison over an arbitrary ordered ring is a sum of the hypotheses case by case" (fun () ->
      (* Such a ring's order is not decided by cases, so the goal is not
         refuted in its negation. The cases of each absolute value are
         hypotheses, and in every combination of them the goal is a sum of
         the bounds. *)
      let imports = [ "open import Algebra.Group.Basic"; "open import Algebra.Monoid"; "open import Algebra.OrderedSemiring";
                      "open import Algebra.Ring.Absolute"; "open import Algebra.Ring.Basic"; "open import Algebra.Ring.Ordered";
                      "open import Algebra.Semiring"; "open import Order.Linear" ] in
      let body = {|lemma triangle:
    fixes α : {linear_ordered_comm_ring}
      and x y z w : α
  assumes x - y ≤ w and y - x ≤ w and y - z ≤ w and z - y ≤ w and z - x ≤ w and x - z ≤ w
    shows |x - y| + |y - z| + |z - x| ≤ 2 ⋅ w
using assms abs_cases[of (x - y)] abs_cases[of (y - z)] abs_cases[of (z - x)]
by arith
|} in
      let proved = loaded "CasewiseSums" imports body in
      check ("proved at grade I: " ^ proved) (proved = "proved"));
  run "a product needs the semiring laws, and a refusal names the theory that gives them" (fun () ->
      (* Read without its products, [2 ⋅ a] is an atom, and the refusal says
         why the rationals were so read and which import gives the laws;
         with that import the same goal is proved. *)
      let imports = [ "open import Algebra.Group.Basic"; "open import Algebra.Monoid"; "open import Algebra.OrderedSemiring";
                      "open import Arithmetic.Rational.Basic"; "import Arithmetic.Rational.Order" ] in
      let doubled = {|lemma doubled:
    fixes a b : ℚ
  assumes a < b
    shows 2 ⋅ a < b + b
using assms
by arith
|} in
      let refused = loaded "ProductAtoms" imports doubled in
      check ("the refusal names Algebra.Semiring: " ^ refused)
        (contains refused "ℚ is read without its products"
         && contains refused "Algebra.Semiring registers a law that gives it");
      let proved = loaded "Products" ("open import Algebra.Semiring" :: imports) doubled in
      check ("with the semiring laws: " ^ proved) (proved = "proved"));
  (* An ordered ring with a pseudo-order whose complement its order is, as
     the reals are intuitionistically: the order is not decided by cases,
     and the laws of ≺ are registered as the library registers them. *)
  let apart = [ "open import Algebra.Group.Basic"; "open import Algebra.Monoid"; "open import Algebra.OrderedSemiring";
                "open import Algebra.Ring.Ordered"; "open import Algebra.Semiring"; "open import Order.Apartness" ] in
  let apart_laws = {|class (ordered_comm_ring α, pseudo_order α) ⇒ apart_ring α where
  satisfying
    cancel_below: z + x ≺ z + y ⇔ x ≺ y,
    zero_below_one: 0 ≺ 1

lemma complement [algebra]:
    fixes α : {apart_ring}
      and x y : α
    shows x ≤ y ⇔ ¬y ≺ x
by (rule le_iff_not_below)

lemma irreflexive [algebra]:
    fixes α : {apart_ring}
      and x : α
    shows ¬x ≺ x
by (rule below_irrefl)

lemma weaken [algebra]:
    fixes α : {apart_ring}
      and x y : α
    shows x ≺ y ⇒ x ≤ y
by (rule below_le)

lemma strict_weak [algebra]:
    fixes α : {apart_ring}
      and x y z : α
    shows x ≺ y ⇒ y ≤ z ⇒ x ≺ z
by (rule below_le_trans)

lemma weak_strict [algebra]:
    fixes α : {apart_ring}
      and x y z : α
    shows x ≤ y ⇒ y ≺ z ⇒ x ≺ z
by (rule le_below_trans)

lemma strict_strict [algebra]:
    fixes α : {apart_ring}
      and x y z : α
    shows x ≺ y ⇒ y ≺ z ⇒ x ≺ z
by (rule below_trans)

lemma cancel [algebra]:
    fixes α : {apart_ring}
      and x y z : α
    shows z + x ≺ z + y ⇔ x ≺ y
by (rule apart_ring.cancel_below)

lemma unit [algebra]:
    fixes α : {apart_ring}
    shows (0 : α) ≺ 1
by (rule apart_ring.zero_below_one)

|} in
  run "a strict goal of a pseudo-order is not proved by refutation" (fun () ->
      (* Refuting ¬x ≺ y to prove x ≺ y would be Markov's principle: the
         goal is refused, and the refusal says why. *)
      let refused = loaded "Markov" apart (apart_laws ^ {|lemma markov:
    fixes α : {apart_ring}
      and x y : α
  assumes x ≤ y
      and ¬y ≤ x
    shows x ≺ y
using assms
by arith
|}) in
      check ("refused: " ^ refused) (contains refused "would be Markov's principle"));
  run "a classical law the bound admits does not stand in for an intuitionistic proof" (fun () ->
      (* With the classical laws of a linear order visible and a classical
         bound: an ordered ring's comparison that is a sum of the hypotheses
         is proved as one, at I, while one that needs the ring's order
         decided by cases keeps the classical split; and the integers' split
         comes from their decidable trichotomy, at I, in the first proof
         that derives it and in the next, which recalls it. *)
      let text = {|theory ClassicalLaws where
open import Algebra.Group.Basic
open import Algebra.Monoid
open import Algebra.OrderedSemiring
open import Algebra.Ring.Basic
open import Algebra.Ring.Ordered
open import Algebra.Semiring
open import Arithmetic.Integer.Basic
open import Arithmetic.Integer.Order
open import Order.Classical
open import Order.Linear

lemma (at grade C) below:
    fixes α : {linear_ordered_comm_ring}
      and x y : α
  assumes x ≤ y
    shows x - y ≤ 0
using assms
by arith

lemma (at grade C) strictly_below:
    fixes α : {linear_ordered_comm_ring}
      and x y : α
  assumes x < y
    shows x - y < 0
using assms
by arith

lemma (at grade C) reversed:
    fixes α : {linear_ordered_comm_ring}
      and x y : α
  assumes ¬x < y
    shows y - x ≤ 0
using assms
by arith

lemma (at grade C) integer_reversed:
    fixes x y : ℤ
  assumes ¬x < y
    shows y ≤ x
using assms
by arith

lemma (at grade C) integer_strict:
    fixes x y : ℤ
  assumes ¬x ≤ y
    shows y < x
using assms
by arith
|} in
      let _, entry = Library_fixture.load_with (Foundation.create (Bootstrap.create ())) "ClassicalLaws" text in
      let excess = match Theory_loader.checked entry with
        | Some checked ->
            List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
            |> List.filter (fun (report : Diagnostic.t) -> report.code = Diagnostic.Statement_excess_grade)
        | None -> [] in
      let at name (report : Diagnostic.t) =
        let needle = "lemma (at grade C) " ^ name ^ ":" in
        let rec find i = if String.sub text i (String.length needle) = needle then i else find (i + 1) in
        report.primary.start = find 0 + String.length "lemma " in
      let lowered name = List.exists (fun report -> at name report && contains report.message "proved at grade I") excess in
      check "the sums are proved at I" (lowered "below" && lowered "strictly_below");
      check "the comparison that needs the split stays classical" (not (List.exists (at "reversed") excess));
      check "the integers' split is intuitionistic where it is derived and where it is recalled"
        (lowered "integer_reversed" && lowered "integer_strict"));
  finish ()
