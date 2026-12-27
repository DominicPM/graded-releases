(** The engine route of [smt] proves goals of each shape from the
    refutations that a search proposes, by kernel replay: a comparison at
    grade I through the decision of its carrier's laws, and an undecided
    goal by reductio only where its grade admits C, which the outcome
    reports. It asserts each premise once, a universal one as a quantified
    fact at the types of the ground terms, and names the universal premises
    it leaves out. The engine's instance of a cited fact replays at I. A
    conditional on a truth value replays its definitional clauses, and the
    engine's simplification of one, by the cases of its condition. A
    leaf without a replayer, or a certificate beyond the allowances of its
    replay, is a gap in its coverage, and a certificate
    that the checker refuses is an engine defect. The extracted engine's
    own refutation replays, its theories withholding no lemma as refused by
    the checker's test, and its model and a spent allowance are the
    route's reasons. The route's search breaks no symmetry of the
    assertions, even of a problem whose symmetry the solver of SMT-LIB
    scripts breaks, since replay covers no refutation that breaks one. An
    arrays interface at every index type reads a function as an array only
    where the decidable equality of its index type resolves, so that an
    observer of whole arrays stays an uninterpreted function. *)
open Graded
open Check

module Engine = Graded_solvers.Smt_engine
module SMT = Engine.Logic.SMT
module Basic = SMT.Certificate.Basic
module Proof = Engine.Logic.Congruence.Proof
module LRAT = Engine.Logic.Propositional.CNF.Proof.LRAT

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.Numeral"; "Algebra.OrderedSemiring";
     "Algebra.Ring.Basic"; "Algebra.Ring.Ordered"; "Algebra.Semiring";
     "Arithmetic.Integer.Basic"; "Arithmetic.Integer.Equality"; "Arithmetic.Integer.Order";
     "Data.Boolean.Basic"; "Data.List.Basic"; "Data.Nat.Equality"; "Foundations.DecidableEquality";
     "Function.Basic"; "Function.Update"; "Order.Linear"] end)

(* An arrays interface at every index type: the update role leaves its
   decidable equality to a store. The route reads only the source laws, so
   the gateway is a trivial one. *)
let arrays = {|theory SmtRouteFixture where
open import Data.Boolean.Basic
open import Foundations.DecidableEquality
import Function.Basic
import Function.Update

/// A certificate accepts only a true problem and a true witness.
def accepts : bool → bool → prop where
  accepts p c = lift (p && c)

/// The proposition a problem denotes.
def denotes : bool → prop where
  denotes p = lift p

/// Accepted certificates prove their problems.
lemma accepts_sound:
  shows ∀p c. accepts p c ⇒ denotes p
by (intro; cases p; cases c; auto simp: accepts.def denotes.def)

/// Total arrays at every index type.
reflection arrays : ι → ε by arrays where {
  checker = accepts,
  interpretation = denotes,
  soundness = accepts_sound,
  term update = @c("Function.Update.update", eq ι → (ι → ε) → ι → ε → ι → ε),
  term constant = (Function.Basic.constant : ε → ι → ε),
  fact read_same = Function.Update.update_same,
  fact read_other = Function.Update.update_other,
  fact read_constant = Function.Basic.constant_apply
}
|}

let theory =
  let checked = match parse_theory (Source.make ~uri:"memory:///SmtRouteFixture.grd" ~version:0 arrays) with
    | Error diagnostic -> failwith diagnostic.Diagnostic.message
    | Ok document ->
        match Theory_document.check (Theory.import ~name:document.name Fixture.theory []) document with
        | Ok checked -> checked.theory
        | Error diagnostic -> failwith diagnostic.Diagnostic.message in
  List.fold_left (fun theory namespace ->
      fst (Theory.apply theory (Command.Open (Ident.of_string namespace)))) checked
    ["Arithmetic.Integer.Basic"; "Arithmetic.Integer.Order"; "Data.Boolean.Basic"; "Data.List.Basic";
     "Function.Update"]
let syntax = Theory.syntax theory
let signature = Theory.signature theory
let parse text = Parser.parse_term syntax ~scope:(Theory.scope theory) text
let control ?(max_steps = 10_000_000) () = Search_control.start {Search_control.default with max_steps}
let number = Graded_rational.natural_of_small
let one = Graded_rational.from_integer Z.one

(* The bit-blasting telescope of a refutation that blasts nothing. *)
let no_blast = {SMT.BitVector.Theory.Blast.Certificate.entries = []; links = []; wire_bound = number 0}

let goal ?(bound = World.intuitionistic) premises conclusion =
  let premises = List.map parse premises and w = parse conclusion in
  let ctx = List.sort_uniq Kernel.alpha_compare
      (List.concat_map Kernel.free_variables (w :: premises)) in
  {Tactics.ctx; asl = List.map (fun premise -> "", Conversion.assumption premise) premises;
   ambient = []; w; bound}

(* The positions that the route gives the assertions and the terms named,
   by quoting them in the same order into a table of its own. *)
let positions ?carrier assertions terms =
  let quotation = Smt_terms.create ~control:(control ()) ~signature ?carrier () in
  let quote text = Smt_terms.quote quotation (parse text) in
  let asserted = List.map quote assertions in
  asserted, List.map quote terms

(* a = b and f a refute the literal ¬(f b) by congruence: the explanation
   cites a = b, f a = ⊤ and f b = ⊥ and chains them to ⊤ = ⊥. *)
let explanation fa fb =
  [Proof.Given (number 0); Given (number 1); Given (number 2); Congruent (fa, fb, [number 0]);
   Symmetric (number 1); Transitive (number 4, number 3); Transitive (number 5, number 2)]

let applications = ["(f : α → prop) a"; "(f : α → prop) b"]

(* The refutation of a = b, f a and the denial ¬(f b), the variables 0 to
   2, with f b the variable 3: congruence gives f b, by the explanation
   that [steps] gives, and the definitional clause ¬(¬(f b)) ∨ ¬(f b) of the
   denial refutes it. *)
let denial_with steps _ =
  let asserted, terms =
    positions ["(a : α) = b"; "(f : α → prop) a"; "¬(f : α → prop) b"] applications in
  let denial = number (List.nth asserted 2) in
  let fa, fb = number (List.nth terms 0), number (List.nth terms 1) in
  Ok (Basic.Refutation ([], [Some fb], no_blast,
    [LRAT.Lemma (number 3, [Engine.Negative (number 0); Negative (number 1); Positive (number 3)],
                 Basic.Congruence (steps fa fb));
     Lemma (number 4, [Negative (number 2); Negative (number 3)],
            Basic.Rewrite (SMT.Preprocess.Certificate.Definition (denial, number 0)));
     Add (number 5, [], [number 0; number 1; number 3; number 2; number 4])]))

let denial_refutation problem = denial_with explanation problem

let environment () =
  Theory.algebra theory ~control:(control ()) ~show:(Printer.string_of_term (Printer.options syntax))

(* The refutation of x ≤ y, y ≤ z and the denial ¬(x ≤ z), the variables
   0 to 2, with x ≤ z the variable 3: the definitional clause of the denial
   and the combination of x ≤ y, y ≤ z and ¬(x ≤ z), each with the Farkas
   weight [weight]. *)
let transitive_with weight environment _ =
  let carrier ty = Result.to_option
      (Linear_arithmetic.ordered_carrier environment ~context:[] ~bound:World.intuitionistic ty) in
  let asserted, terms = positions ~carrier
      ["(x : ℤ) ≤ y"; "(y : ℤ) ≤ z"; "¬((x : ℤ) ≤ z)"] ["(x : ℤ) ≤ z"] in
  let at k = number (List.nth asserted k) and comparison = number (List.hd terms) in
  Ok (Basic.Refutation ([], [Some comparison], no_blast,
    [LRAT.Lemma (number 3, [Engine.Negative (number 2); Negative (number 3)],
                 Basic.Rewrite (SMT.Preprocess.Certificate.Definition (at 2, number 0)));
     Lemma (number 4, [Negative (number 0); Negative (number 1); Positive (number 3)],
            Basic.Farkas [(weight, Engine.Positive (at 0)); (weight, Positive (at 1));
                          (weight, Negative comparison)]);
     Add (number 5, [], [number 0; number 1; number 2; number 3; number 4])]))

let transitive_refutation environment problem = transitive_with one environment problem

(* A library lemma generic in its element type: ∀xs. reverse (reverse xs) = xs. *)
let reverse_reverse = Fixture.fact "Data.List.Basic.reverse_reverse"

(* The arrays interfaces and the datatypes that the method gives the route. *)
let interfaces = Theory.reflections theory
let datatypes = syntax.datatypes

(* The datatypes registered across the fixture's theories, the truth values
   among them. *)
let registered = Environment.datatypes Fixture.environment

let prove ?arithmetic ?(facts = []) ?(datatypes = datatypes) ?max_steps search goal =
  Smt_route.prove ~control:(control ?max_steps ()) ~signature ?arithmetic ~interfaces ~datatypes
    ~search:{Smt_route.propose = search; remaining = search;
             explore = (fun _ -> Error "this search proposes refutations only"); refusals = (fun () -> 0)}
    facts goal

(* The extracted engine's search. Its theories send only lemmas that the
   checker's test accepts, so a search that withholds one as refused is a
   defect of a theory's solver. *)
let engine ?work () =
  let search = Smt_route.engine ~control:(control ()) ?work () in
  fun problem ->
    let proposal = search.propose problem in
    check_eq "the lemmas withheld as refused by the checker's test" ~show:string_of_int 0 (search.refusals ());
    proposal

let concludes (goal : Tactics.goal) theorem =
  check "the theorem concludes the goal" (Kernel.alpha_equal (Kernel.conclusion theorem) goal.w);
  check "the hypotheses are the goal's premises"
    (List.for_all (fun h ->
         List.exists (fun (_, p) -> Kernel.alpha_equal h (Kernel.conclusion p)) goal.asl)
        (Kernel.hypotheses theorem))

let proved name ?arithmetic ?facts ?datatypes ?max_steps search goal =
  run name (fun () ->
      match prove ?arithmetic ?facts ?datatypes ?max_steps search goal with
      | Smt_route.Proved theorem ->
          concludes goal theorem;
          check "the grade is I" (World.leq (Kernel.grade theorem) World.intuitionistic)
      | Classical _ -> failwith "the route used reductio"
      | Refused reason | Defect reason -> failwith reason)

let classical name ?arithmetic search goal =
  run name (fun () ->
      match prove ?arithmetic search goal with
      | Smt_route.Classical theorem ->
          concludes goal theorem;
          check "the grade is above I" (not (World.leq (Kernel.grade theorem) World.intuitionistic))
      | Proved _ -> failwith "the route reported no reductio"
      | Refused reason | Defect reason -> failwith reason)

let refused name ?arithmetic ?facts ~reason search goal =
  run name (fun () ->
      match prove ?arithmetic ?facts search goal with
      | Smt_route.Refused message -> check_eq "the reason" ~show:Fun.id reason message
      | Proved _ | Classical _ -> failwith "the route gave a theorem"
      | Defect message -> failwith ("an engine defect: " ^ message))

let () =
  proved "falsity follows from a replayed refutation of the premises" denial_refutation
    (goal ["(a : α) = b"; "(f : α → prop) a"; "¬(f : α → prop) b"] "⊥");
  proved "a negation asserts its body" denial_refutation
    (goal ["(a : α) = b"; "(f : α → prop) a"] "¬(¬(f : α → prop) b)");
  run "a conjunction is refuted conjunct by conjunct" (fun () ->
      let searches = ref 0 in
      let search problem = incr searches; denial_refutation problem in
      let goal = goal ["(a : α) = b"; "(f : α → prop) a"]
          "¬(¬(f : α → prop) b) ∧ (¬(f : α → prop) b ⇒ ⊥)" in
      (match prove search goal with
       | Smt_route.Proved theorem -> concludes goal theorem
       | Classical _ -> failwith "the route used reductio"
       | Refused reason | Defect reason -> failwith reason);
      check_eq "the searches" ~show:string_of_int 2 !searches);
  run "a repeated premise or fact is asserted once" (fun () ->
      let asserted = ref [] in
      let search (problem : SMT.Certificate.Check.problem) =
        asserted := problem.assertions; denial_refutation problem in
      let goal = goal ["(a : α) = b"; "(f : α → prop) a"; "(a : α) = b"; "¬(f : α → prop) b"] "⊥" in
      (match prove ~facts:[Conversion.assumption (parse "(f : α → prop) a")] search goal with
       | Smt_route.Proved theorem -> concludes goal theorem
       | Classical _ -> failwith "the route used reductio"
       | Refused reason | Defect reason -> failwith reason);
      check_eq "the assertions" ~show:string_of_int 3 (List.length !asserted));
  (let environment = environment () in
   proved "a comparison follows at I from a refutation of its denial" ~arithmetic:environment
     (transitive_refutation environment) (goal ["(x : ℤ) ≤ y"; "(y : ℤ) ≤ z"] "(x : ℤ) ≤ z"));
  (let environment = environment () in
   proved "a disjunction of comparisons follows at I by cases on each" ~arithmetic:environment
     (engine ()) (goal ["(x : ℤ) ≤ y"] "(x : ℤ) < y ∨ x = y");
   proved "comparisons under a conjunction and a disjunction follow at I by cases on each"
     ~arithmetic:environment (engine ())
     (goal ["(x : ℤ) ≤ 1"] "((0 : ℤ) ≤ x ∧ x ≤ 1) ∨ x < 0"));
  proved "a conditional on a truth value replays its definitional clauses at I" ~datatypes:registered
    (engine ())
    (goal ["(b : bool) = True"] "(if (b : bool) then (x : α) else y) = x");
  (let environment = environment () in
   proved "the engine's simplification of a conditional replays by the cases of its condition"
     ~arithmetic:environment ~datatypes:registered (engine ())
     (goal ["(if (b : bool) then (1 : ℤ) else (2 : ℤ)) = (2 : ℤ)"] "(b : bool) = False"));
  proved "an undecided goal follows at I by chaining over the lemmas of its denial's refutation"
    denial_refutation (goal ["(a : α) = b"; "(f : α → prop) a"] "(f : α → prop) b");
  proved "chaining is preferred to reductio where the grade admits C" denial_refutation
    (goal ~bound:World.classical ["(a : α) = b"; "(f : α → prop) a"] "(f : α → prop) b");
  (* x0 = xn through n diamonds, (xi = yi ∧ yi = xi+1) ∨ (xi = zi ∧ zi = xi+1):
     valid at I by cases on each disjunction, chained one diamond after
     another rather than each within the cases of the one before. *)
  (let diamonds n =
     goal (List.init n (fun i ->
         Printf.sprintf "((x%d : α) = y%d ∧ y%d = x%d) ∨ (x%d = z%d ∧ z%d = x%d)" i i i (i + 1) i i i (i + 1)))
       (Printf.sprintf "(x0 : α) = x%d" n) in
   proved "a chain of 5 diamonds of equations follows at I by joining the cases of each" (engine ())
     (diamonds 5);
   proved "a chain of 100 diamonds of equations follows at I by joining the cases of each"
     ~max_steps:100_000_000 (engine ~work:1_000_000_000 ()) (diamonds 100));
  (* Tables of g and h on four values a0 … a3 and arguments among them:
     each law follows at I by cases on the values of its own two arguments,
     a split of a four-way disjunction at one depth. Closing the
     conjunction law by law keeps the cases of one from nesting within
     those of the other, and a case of one law splits next on that law's
     own arguments, not on the other law's. *)
  (let values = ["a0"; "a1"; "a2"; "a3"] in
   let among x = String.concat " ∨ " (List.map (Printf.sprintf "(%s : α) = %s" x) values) in
   let table f c = List.concat_map (fun a -> List.map (fun b ->
       Printf.sprintf "(%s : α → α → α) %s %s = (%s : α)" f a b c) values) values in
   proved "a conjunction of laws, each by cases on its own arguments, follows at I law by law" (engine ())
     (goal (List.map among ["x"; "y"; "p"; "q"] @ table "g" "c" @ table "h" "d")
        "(g : α → α → α) x y = c ∧ (h : α → α → α) p q = d"));
  proved "an implication assumes its antecedents as assertions" denial_refutation
    (goal [] "(a : α) = b ⇒ (f : α → prop) a ⇒ (f : α → prop) b");
  refused "the search's reason names the universal premises left out"
    ~reason:"the engine found a model of the assertions (1 universal premise was left out: a bound variable is applied)"
    (fun _ -> Error Smt_route.Satisfied)
    (goal ["∀g : α → prop. g a"; "(f : α → prop) a"] "⊥");
  refused "a universal premise whose type variables no ground term fixes is left out"
    ~reason:"the engine found a model of the assertions (1 universal premise was left out: no ground term fixes a type variable)"
    (fun _ -> Error Smt_route.Satisfied)
    ~facts:[reverse_reverse] (goal ["(a : α) = b"] "⊥");
  run "a universal premise is a quantified fact of the problem" (fun () ->
      let facts = ref [] in
      let search (problem : SMT.Certificate.Check.problem) =
        facts := problem.facts; Error Smt_route.Satisfied in
      ignore (prove search (goal ["∀x : α. (f : α → α) (f x) = x"; "(f : α → α) a ≠ a"] "⊥"));
      check_eq "the facts" ~show:string_of_int 1 (List.length !facts));
  (proved "an existential premise is opened at a fresh witness" (engine ())
     (goal ["∃x : α. (f : α → prop) x ∧ x = a"; "¬(f : α → prop) a"] "⊥");
   proved "an opened existential premise still meets the goal it states" (engine ())
     (goal ["∃x : α. (f : α → prop) x"] "∃x : α. (f : α → prop) x");
   proved "an existential antecedent is opened" (engine ())
     (goal [] "(∃x : α. (f : α → prop) x ∧ x = a) ⇒ (f : α → prop) a");
   proved "an existential antecedent of a premise makes it a universal fact" (engine ())
     (goal ["(∃x : α. (f : α → prop) x) ⇒ (g : α → prop) a"; "(f : α → prop) b"; "¬(g : α → prop) a"] "⊥");
   proved "a universal consequent of a premise is moved outwards" (engine ())
     (goal ["(p : prop) ⇒ ∀x : α. (f : α → prop) x"; "(p : prop)"; "¬(f : α → prop) a"] "⊥");
   proved "a denied existential premise is a universal fact" (engine ())
     (goal ["¬∃x : α. (f : α → prop) x"; "(f : α → prop) a"] "⊥");
   proved "a conjunction with a quantified conjunct is split" (engine ())
     (goal ["(∃x : α. (f : α → prop) x) ∧ (∀y : α. ¬(f : α → prop) y)"] "⊥");
   proved "a universal under a disjunction is a fact the engine instantiates" (engine ())
     (goal ["(∀x : α. (f : α → prop) x) ∨ (p : prop)"; "¬(p : prop)"; "¬(f : α → prop) a"] "⊥");
   proved "a failed universal with a stable matrix replays its Skolem witness at I" (engine ())
     (goal ["(r : α → prop) a"; "(∀x : α. ¬((f : α → β) x = c)) ⇒ (p : prop)"; "¬(p : prop)";
            "∀y : α. (g : β → γ) ((f : α → β) y) = d"; "(g : β → γ) c ≠ d"] "⊥");
   let denied = ["¬∀x : α. (f : α → prop) x ∨ (g : α → prop) x"; "∀y : α. (f : α → prop) y"] in
   classical "a denied universal premise is opened by reductio where the grade admits C" (engine ())
     (goal ~bound:World.classical denied "⊥");
   run "a denied universal premise stays an atom at I" (fun () ->
       match prove (engine ()) (goal denied "⊥") with
       | Smt_route.Refused _ -> ()
       | Proved _ | Classical _ -> failwith "the route gave a theorem"
       | Defect message -> failwith ("an engine defect: " ^ message)));
  refused "a word equation without the replay of machine words is a gap in coverage"
    ~reason:"a lemma on machine words needs the goal's computation"
    (fun _ -> Ok (Basic.Refutation ([], [], no_blast,
                    [LRAT.Lemma (number 3, [], Basic.WordEquation)])))
    (goal ["(a : α) = b"; "(f : α → prop) a"; "¬(f : α → prop) b"] "⊥");
  (let environment = environment () in
   let huge = Graded_rational.from_integer (Z.shift_left Z.one 5000) in
   refused "a certificate beyond the allowances of its replay is refused" ~arithmetic:environment
     ~reason:"the refutation exceeds the allowances of its replay: \
              generated LRA certificate exceeds its exact arithmetic allowance"
     (transitive_with huge environment) (goal ["(x : ℤ) ≤ y"; "(y : ℤ) ≤ z"] "(x : ℤ) ≤ z"));
  refused "an extensionality lemma is a gap at I" ~arithmetic:(environment ())
    ~reason:"an array extensionality lemma is classical, and the goal's grade does not admit C"
    (engine ())
    (goal ["(f : ℕ → α)(i := f i) ≠ f"] "⊥");
  classical "an extensionality lemma replays where the grade admits C" ~arithmetic:(environment ())
    (engine ())
    (goal ~bound:World.classical ["(f : ℕ → α)(i := f i) ≠ f"] "⊥");
  proved "a store at integer indices reads through the interface at every index type"
    ~arithmetic:(environment ()) (engine ())
    (goal ["(i : ℤ) ≠ j"] "(f : ℤ → α)(i := x) j = f j");
  proved "an observer of whole arrays, whose index type has no decidable equality, stays uninterpreted"
    ~arithmetic:(environment ()) (engine ())
    (goal ["(s : ℕ → α) = t"] "(observe : (ℕ → α) → β) s = observe t");
  (let environment = environment () in
   proved "a comparison that the laws decide is split into cases at I" ~arithmetic:environment
     (engine ())
     (goal ["(x : ℤ) ≤ y ⇒ (f : ℤ → α) x = c"; "(y : ℤ) < x ⇒ (f : ℤ → α) x = c"] "(f : ℤ → α) x = c"));
  classical "excluded middle follows by reductio where the grade admits C"
    (engine ())
    (goal ~bound:World.classical [] "(p : prop) ∨ ¬p");
  refused "excluded middle is refused at I, naming where chaining stopped"
    ~reason:"the refutation of ¬G gives G only by reductio, at grade C, which the goal's grade does not \
             admit: no law decides G, and chaining from the premises stopped where every lemma has fired or \
             holds without concluding the goal"
    (engine ())
    (goal [] "(p : prop) ∨ ¬p");
  refused "a model the engine finds is the route's reason"
    ~reason:"the engine found a model of the assertions"
    (engine ()) (goal ["(a : α) = b"] "⊥");
  refused "a search beyond its allowance proposes nothing"
    ~reason:"the engine's search spent its allowance of 1 steps; raise smt (work n)"
    (engine ~work:1 ())
    (goal ["(a : α) = b"; "(f : α → prop) a"; "¬(f : α → prop) b"] "⊥");
  run "the route's search breaks no symmetry that the script solver breaks" (fun () ->
      (* Three pigeons x, y and z in the two holes a and b, whose exchange
         maps the assertions to themselves. *)
      let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)\n\
                    (declare-const x U)(declare-const y U)(declare-const z U)\n\
                    (assert (or (= x a) (= x b)))(assert (or (= y a) (= y b)))(assert (or (= z a) (= z b)))\n\
                    (assert (not (= x y)))(assert (not (= x z)))(assert (not (= y z)))(check-sat)\n" in
      check "the script solver breaks the symmetry of the holes"
        (Solver_control.unbudgeted (fun () ->
             let bytes = Engine.Data.Bytes.Basic.of_list
                 (List.init (String.length script) (fun at -> number (Char.code script.[at]))) in
             match Engine.Logic.SMT.SMTLIB.Solve.solve_script bytes Engine.Logic.SMT.Engine.script_defaults with
             | Inr {answered_outcomes = [Refuted (Basic.Symmetric _)]; _} -> true
             | Inr _ | Inl _ -> false));
      let engine = Smt_route.engine ~control:(control ()) () in
      let proposals = ref [] in
      let search problem =
        let proposal = engine.propose problem in
        proposals := proposal :: !proposals;
        proposal in
      ignore (prove search
                (goal ["(x : α) = a ∨ x = b"; "(y : α) = a ∨ y = b"; "(z : α) = a ∨ z = b";
                       "¬((x : α) = y)"; "¬((x : α) = z)"; "¬((y : α) = z)"] "⊥"));
      check "the route's search proposes refutations" (not (List.is_empty !proposals));
      check_eq "the lemmas withheld as refused by the checker's test" ~show:string_of_int 0 (engine.refusals ());
      check "none of which breaks a symmetry"
        (List.for_all (function
             | Ok (Basic.Refutation _) -> true
             | Ok (Basic.Cases _ | Basic.Symmetric _) | Error _ -> false) !proposals));
  run "a proposal that breaks a symmetry is an engine defect" (fun () ->
      let broken problem = Result.map (fun inner -> Basic.Symmetric ([], [], inner)) (denial_refutation problem) in
      match prove broken (goal ["(a : α) = b"; "(f : α → prop) a"; "¬(f : α → prop) b"] "⊥") with
      | Smt_route.Defect reason ->
          check_eq "the reason" ~show:Fun.id
            "the certificate breaks a symmetry of the assertions, which the route's search never does" reason
      | Proved _ | Classical _ -> failwith "the route gave a theorem"
      | Refused reason -> failwith ("a coverage gap: " ^ reason));
  run "a certificate that the checker refuses is an engine defect" (fun () ->
      let truncated fa fb = List.filteri (fun index _ -> index < 6) (explanation fa fb) in
      match prove (denial_with truncated)
              (goal ["(a : α) = b"; "(f : α → prop) a"; "¬(f : α → prop) b"] "⊥") with
      | Smt_route.Defect reason -> check_eq "the reason" ~show:Fun.id "smt: the generated checker refuses the certificate" reason
      | Proved _ | Classical _ -> failwith "the route gave a theorem"
      | Refused reason -> failwith ("a coverage gap: " ^ reason));
  finish ()
