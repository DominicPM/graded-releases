(** Source satisfaction projects to actual kernel clauses before native search. *)
open Graded
open Check
open Kernel
module Engine = Graded_solvers.Smt_engine
module Engine_problem = Engine.Logic.Propositional.SAT.Problem
module Engine_answer = Engine.Logic.Propositional.SAT.Certify
module Engine_step = Engine.Logic.Propositional.CNF.Proof.LRAT
module Fixture = Fixture.Make (struct let theories =
  ["Algebra.Numeral"; "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Algebra";
   "Arithmetic.Natural.Basic"; "Data.Boolean.Basic";
   "Data.List.Basic"; "Logic.Propositional.CNF.Basic"; "Logic.Propositional.CNF.Semantics"] end)
let source = {|theory ModelProjection where
open import Algebra.Numeral
open import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Algebra
open import Arithmetic.Natural.Basic
open import Data.Boolean.Basic
open import Data.List.Basic
open import Logic.Propositional.CNF.Basic
open import Logic.Propositional.CNF.Semantics

/// An unrelated but valid generic registry interface: semantic evidence is explicit.
def accepts : prop → prop → prop where accepts p certificate = p
def denotes : prop → prop where denotes p = p
lemma accepts_sound:
  shows ∀p certificate. accepts p certificate ⇒ denotes p
by (simp add: accepts.def denotes.def)

/// A compact closed query retains its source term across clausal replay.
def contradiction : ℕ → cnf ℕ where
  contradiction n = [[Positive n]; [Negative n]]

/// A closed block query exercises outer-list evaluation independently of each CNF head.
def contradiction_blocks : list (cnf ℕ) where
  contradiction_blocks = [[[Positive 2; Positive 0]]; [[Negative 2]; [Negative 0]]]

lemma block_semantics:
  shows (∀v : ℕ → bool. v ⊨ concat ([] : list (cnf ℕ))) ∧
    (∀v : ℕ → bool. ∀block : cnf ℕ. ∀blocks : list (cnf ℕ).
      v ⊨ concat (block # blocks) ⇔ v ⊨ block ∧ v ⊨ concat blocks)
by simp
|}
let theory = (success (check_document Fixture.theory source)).theory
let signature = Theory.signature theory
let parse = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory)
let fact name = List.hd (Theory.fact theory (Ident.of_string name)).theorems
let terms = List.map (fun (name, value) -> name, parse value) [
  "clauses_nil", "([] : cnf ℕ)";
  "clauses_cons", "(Cons : clause ℕ → cnf ℕ → cnf ℕ)";
  "clause_nil", "([] : clause ℕ)";
  "clause_cons", "(Cons : literal ℕ → clause ℕ → clause ℕ)";
  "positive", "(Positive : ℕ → literal ℕ)";
  "negative", "(Negative : ℕ → literal ℕ)";
  "cnf_satisfies", "(satisfies : (ℕ → bool) → cnf ℕ → prop)";
  "clause_satisfies", "(satisfies_clause : (ℕ → bool) → clause ℕ → prop)";
  "cnf_unsatisfiable", "(unsatisfiable : cnf ℕ → prop)";
  "valuation_atom", "(λv : ℕ → bool. λn : ℕ. lift (v n))" ]
let evidence = fact "Logic.Propositional.CNF.Semantics.satisfaction_equations"
let block_terms = [
  "blocks_nil", parse "([] : list (cnf ℕ))";
  "blocks_cons", parse "(Cons : cnf ℕ → list (cnf ℕ) → list (cnf ℕ))";
  "blocks_concat", parse "(concat : list (cnf ℕ) → cnf ℕ)" ]
let blocks_evidence = fact "ModelProjection.block_semantics"
let entry ?origin ?(terms = terms) ?(evidence = evidence) ?(block_evidence = blocks_evidence)
    ?(blocks = false) () =
  let terms = if blocks then terms @ block_terms else terms in
  let facts = ["clausal_semantics", evidence] @
      (if blocks then ["block_semantics", block_evidence] else []) in
  Reflection_registry.entry signature ~name:(Ident.of_string "model_projection") ~handler:"test"
    ~carrier:prop_type ~checker:(parse "ModelProjection.accepts")
    ~interpretation:(parse "ModelProjection.denotes") ~soundness:(fact "ModelProjection.accepts_sound")
    ~terms ~facts ?origin ()
let control () = Search_control.start Search_control.default
let numerals control =
  Option.get (Evaluation.numerals (Theory.algebra theory ~control ~show:(fun _ -> "source model"))
    (Tactics.mk_goal ~bound:World.choice Syntax.truth_term))
let prepare control descriptor formula =
  Reflective_cnf.prepare ~control ~signature ~bound:World.intuitionistic ~numerals:(numerals control)
    ~dimension:3 descriptor (parse formula)
let solve control prepared = Solver_control.with_charge ~charge:(Search_control.charge control) (fun () ->
    Engine.solve (Graded_rational.natural_of_small 1000) (Reflective_cnf.problem prepared))
let n = Graded_rational.natural_of_small

let () =
  run "checked CNF blocks retain exact order and source correspondence" (fun () ->
    let request = control () in
    let descriptor = Reflective_cnf.create ~control:request ~signature (entry ~blocks:true ()) in
    let equation = fact "ModelProjection.contradiction_blocks.def" in
    let prepared = Reflective_cnf.prepare_blocks ~control:request ~signature
        ~bound:World.intuitionistic ~numerals:(numerals request) ~dimension:3 descriptor ~equation in
    let positive i = Engine.Positive (n i) and negative i = Engine.Negative (n i) in
    check "separately decoded heads concatenate in their original clause and literal order"
      ((Reflective_cnf.source_problem prepared).Engine_problem.clause_list =
        [[positive 2; positive 0]; [negative 2]; [negative 0]]);
    let certificate = match solve request prepared with
      | Engine_answer.Unsat certificate -> Clausal_refutation.Trimmed certificate
      | _ -> failwith "the checked block query has no native refutation" in
    let theorem = Reflective_cnf.reconstruct ~control:request prepared certificate in
    check "block replay proves exactly the original checked concatenation"
      (closed_constructive theorem && Signature.admits signature theorem &&
       Kernel.alpha_equal (conclusion theorem)
         (parse "unsatisfiable (concat ModelProjection.contradiction_blocks)"));
    let refuses_equation description expected equation =
      let request = control () in
      refused_with description expected (fun () -> Reflective_cnf.prepare_blocks ~control:request ~signature
        ~bound:World.intuitionistic ~numerals:(numerals request) ~dimension:3 descriptor ~equation) in
    refuses_equation "a concrete CNF equation is not accepted as an outer-block evaluation"
      "clausal reflection: block evaluation has another list type" (Conversion.reflexive (parse "([[Positive 0]] : cnf ℕ)"));
    refuses_equation "an unevaluated outer block list is refused before native search"
      "clausal reflection: block evaluation contains a non-constructor outer list" (Conversion.reflexive (parse "ModelProjection.contradiction_blocks"));
    refused_with "a partial outer-block role packet is refused before projection"
      "clausal reflection: the block reflection roles must be registered together"
      (fun () -> Reflective_cnf.create ~control:(control ()) ~signature
        (entry ~terms:(terms @ [List.hd block_terms]) ()));
    let parts = Logic.conjuncts blocks_evidence in
    let reversed = Logic.conj (List.nth parts 1) (List.hd parts) in
    refused_with "block semantic equations are checked in their exact declared order"
      "clausal reflection: a block semantic equation differs from its required schema"
      (fun () -> Reflective_cnf.create ~control:(control ()) ~signature
        (entry ~blocks:true ~block_evidence:reversed ()));
    let empty_equation = Conversion.reflexive (parse "([] : list (cnf ℕ))") in
    let empty = Reflective_cnf.prepare_blocks ~control:request ~signature
        ~bound:World.intuitionistic ~numerals:(numerals request) ~dimension:0 descriptor
        ~equation:empty_equation in
    check "the checked empty block list produces the exact empty native conjunction"
      ((Reflective_cnf.source_problem empty).Engine_problem.clause_list = []);
    refused_with "even an empty block list retains the native dimension bound"
      "clausal reflection: the dimension exceeds the native watch-index range"
      (fun () -> Reflective_cnf.prepare_blocks ~control:(control ()) ~signature
        ~bound:World.intuitionistic ~numerals:(numerals request) ~dimension:(-1) descriptor
        ~equation:empty_equation);
    let stop = ref false in
    let stopped = Search_control.start {Search_control.default with cancelled = (fun () -> !stop)} in
    stop := true;
    check "outer block preparation preserves caller cancellation"
      (match Reflective_cnf.prepare_blocks ~control:stopped ~signature
          ~bound:World.intuitionistic ~numerals:(numerals request) ~dimension:3 descriptor ~equation with
       | _ -> false | exception Search_control.Cancelled -> true));
  run "compact queries retain checked source correspondence through kernel replay" (fun () ->
    let request = control () in
    let descriptor = Reflective_cnf.create ~control:request ~signature (entry ()) in
    let algebra = Theory.algebra theory ~control:request ~show:(fun _ -> "compact query") in
    let environment = Theory.computation theory ~simplifier:(Theory.simplifier theory ~control:request) algebra in
    let query = parse "ModelProjection.contradiction 0" in
    let equations = [fact "ModelProjection.contradiction.def"] in
    let prepared = Reflective_cnf_query.prepare environment ~equations ~bound:World.intuitionistic
        ~dimension:3 descriptor query in
    let certificate = Solver_control.with_charge ~charge:(Search_control.charge request) (fun () ->
        match Engine.solve (n 1000) (Reflective_cnf_query.problem prepared) with
        | Engine_answer.Unsat certificate -> Clausal_refutation.Trimmed certificate
        | _ -> failwith "no compact-query certificate") in
    let proof = Reflective_cnf_query.reconstruct ~control:request ~signature
        ~bound:World.intuitionistic prepared certificate in
    check "the closed theorem mentions the exact compact query, not its expanded list"
      (closed_constructive proof && Signature.admits signature proof && Kernel.alpha_equal
        (conclusion proof) (make_application (Reflective_cnf.unsatisfiable descriptor, query)));
    refused_with "a malformed candidate cannot supply compact-query validity"
      "sat: RUP hints do not reach a contradiction"
      (fun () -> Reflective_cnf_query.reconstruct ~control:request ~signature
          ~bound:World.intuitionistic prepared (Clausal_refutation.Untrimmed [Engine_step.Add (n 2, [], [n 0])]));
    refused_with "a foreign receiver cannot import prepared source evidence"
      "clausal reflection: semantic evidence belongs to another signature"
      (fun () -> Reflective_cnf_query.reconstruct ~control:request ~signature:Signature.initial
          ~bound:World.intuitionistic prepared certificate);
    let stop = ref false in
    let stopped = Search_control.start {Search_control.default with cancelled = (fun () -> !stop)} in
    stop := true;
    check "cancellation survives compact-query reconstruction"
      (match Reflective_cnf_query.reconstruct ~control:stopped ~signature ~bound:World.intuitionistic
          prepared certificate with _ -> false | exception Search_control.Cancelled -> true));
  run "source clauses are refuted by shared kernel replay" (fun () ->
    let control = control () in
    let descriptor = Reflective_cnf.create ~control ~signature (entry ()) in
    List.iter (fun formula ->
      let prepared = prepare control descriptor formula in
      let steps = match solve control prepared with Engine_answer.Unsat steps -> steps
        | _ -> failwith "the actual prepared contradiction has no native certificate" in
      let theorem = Reflective_cnf.reconstruct ~control prepared (Clausal_refutation.Trimmed steps) in
      check "source unsatisfiability is closed, intuitionistic and exact"
        (closed_constructive theorem && Signature.admits signature theorem
         && Kernel.alpha_equal (conclusion theorem) (parse ("unsatisfiable (" ^ formula ^ ")"))))
      ["([[Positive 0]; [Negative 0]] : cnf ℕ)";
       "([[Positive 0; Positive 0]; [Negative 0]] : cnf ℕ)";
       "([[Positive 2; Positive 0]; [Negative 2]; [Negative 0]] : cnf ℕ)";
       "([[Positive 0; Positive 1]; [Negative 0; Positive 1]; [Positive 0; Negative 1]; [Negative 0; Negative 1]] : cnf ℕ)";
       "([[]] : cnf ℕ)"]);
  run "source-clause proof construction is charged to demanded replay" (fun () ->
    let request = control () in
    let descriptor = Reflective_cnf.create ~control:request ~signature (entry ()) in
    let wide = "[" ^ String.concat ";" (List.init 96 (fun _ -> "Positive 0")) ^ "]" in
    let source = parse ("([" ^ wide ^ "; [Negative 0]] : cnf ℕ)") in
    let numeric = numerals request in
    let prepared, preparation_work = work (fun () ->
        Reflective_cnf.prepare ~control:request ~signature ~bound:World.intuitionistic
          ~numerals:numeric ~dimension:3 descriptor source) in
    let theorem, replay_work = work (fun () -> Reflective_cnf.reconstruct ~control:(control ()) prepared
        (Clausal_refutation.Untrimmed [Engine_step.Add (n 2, [], [n 0; n 1])])) in
    Printf.eprintf "source clause proof work: preparation=%d replay=%d\n%!" preparation_work replay_work;
    check "preparation reads the source while demanded replay pays for its wide-clause proof"
      (preparation_work < replay_work);
    check "deferred repeated-literal proofs retain exact constructive source semantics"
      (closed_constructive theorem && Signature.admits signature theorem
       && Kernel.alpha_equal (conclusion theorem) (make_application (List.assoc "cnf_unsatisfiable" terms, source))));
  run "unused source clauses defer their proofs without retaining the preparing request" (fun () ->
    let descriptor = Reflective_cnf.create ~control:(control ()) ~signature (entry ()) in
    let wide = "[" ^ String.concat ";" (List.init 96 (fun _ -> "Positive 0")) ^ "]" in
    let formula = "([[]; " ^ wide ^ "] : cnf ℕ)" in
    let watched = Weak.create 1 in
    let stopped = ref false in
    let capture () =
      let payload = Source.make ~uri:"memory:///preparing-clausal-request" ~version:0 (String.make 2_000_000 'x') in
      Weak.set watched 0 (Some payload);
      let request = Search_control.start {Search_control.default with cancelled = (fun () ->
          ignore (Source.text payload); !stopped)} in
      prepare request descriptor formula in
    let prepared = capture () in
    stopped := true;
    Gc.full_major (); Gc.full_major ();
    check "deferred clauses retain no preparation control, callback payload or numeral state"
      (not (Weak.check watched 0));
    let certificate = Clausal_refutation.Untrimmed [Engine_step.Add (n 2, [], [n 0])] in
    let theorem = Reflective_cnf.reconstruct ~control:(control ()) prepared certificate in
    check "the used empty clause proves the complete original source query under a fresh request"
      (closed_constructive theorem && Signature.admits signature theorem
       && Kernel.alpha_equal (conclusion theorem) (parse ("unsatisfiable (" ^ formula ^ ")")));
    check "even a previously prepared proof obeys the reconstructing caller's work allowance"
      (match Work_budget.with_limit ~steps:1 ~poll:ignore (fun () ->
          Reflective_cnf.reconstruct ~control:(control ()) prepared certificate) with
       | _ -> false | exception Work_budget.Exhausted -> true);
    let bad_tail = "([[]; [Positive 3]] : cnf ℕ)" in
    refused_with "an unused malformed source clause is still rejected before native search"
      "clausal reflection: a literal index is outside the declared dimension"
      (fun () -> prepare (control ()) descriptor bad_tail));
  run "satisfiable source models cannot be replaced by forged traces" (fun () ->
    let control = control () in
    let descriptor = Reflective_cnf.create ~control ~signature (entry ()) in
    (* The empty clause is added with the next identifier after the
       formula's clauses, so only its missing justification refuses it. *)
    List.iter (fun (formula, clauses) ->
      let prepared = prepare control descriptor formula in
      check "native models remain candidates" (match solve control prepared with Engine_answer.Sat _ -> true | _ -> false);
      refused_with "an unjustified empty clause never proves unsatisfiability"
        "sat: RUP hints do not reach a contradiction" (fun () ->
          Reflective_cnf.reconstruct ~control prepared
            (Clausal_refutation.Untrimmed [Engine_step.Add (n clauses, [], [])])))
      ["([] : cnf ℕ)", 0; "([[Positive 0]] : cnf ℕ)", 1; "([[Positive 0; Negative 0]] : cnf ℕ)", 1]);
  run "semantic roles are exact checked contracts" (fun () ->
    let control = control () in
    let swapped = ("valuation_atom", parse "(λv : ℕ → bool. λn : ℕ. ¬lift (v n))")
        :: List.remove_assoc "valuation_atom" terms in
    refused_with "a well-typed polarity mismatch is refused before search"
      "clausal reflection: a semantic equation differs from its required schema"
      (fun () -> Reflective_cnf.create ~control ~signature (entry ~terms:swapped ()));
    refused_with "missing semantic operations are refused"
      "reflection interface: missing term role cnf_satisfies"
      (fun () -> Reflective_cnf.create ~control ~signature
        (entry ~terms:(List.remove_assoc "cnf_satisfies" terms) ()));
    refused_with "aliased literal polarities are refused"
      "clausal reflection: the literal polarity roles must differ"
      (fun () -> Reflective_cnf.create ~control ~signature (entry
        ~terms:(("negative", List.assoc "positive" terms) :: List.remove_assoc "negative" terms) ()));
    refused_with "a clause role cannot take the type of another list"
      "clausal reflection: wrong type for codec role clause_cons"
      (fun () -> Reflective_cnf.create ~control ~signature (entry
        ~terms:(("clause_cons", List.assoc "clauses_cons" terms) :: List.remove_assoc "clause_cons" terms) ()));
    refused_with "a semantic packet cannot be admitted by a foreign receiving signature"
      "reflection interface: a term is foreign to this signature"
      (fun () -> Reflective_cnf.create ~control ~signature:Signature.initial (entry ()));
    let descriptor = Reflective_cnf.create ~control ~signature (entry ~evidence:(lift World.classical evidence) ()) in
    refused_with "classical semantic evidence cannot close an intuitionistic model query"
      "clausal reflection: semantic evidence exceeds the requested grade"
      (fun () -> prepare control descriptor "([[]] : cnf ℕ)"));
  run "a permitted stronger semantic proof retains its actual grade" (fun () ->
    let control = control () in
    let descriptor = Reflective_cnf.create ~control ~signature (entry ~evidence:(lift World.classical evidence) ()) in
    let prepared = Reflective_cnf.prepare ~control ~signature ~bound:World.classical ~numerals:(numerals control)
        ~dimension:0 descriptor (parse "([[]] : cnf ℕ)") in
    let steps = match solve control prepared with Engine_answer.Unsat steps -> steps
      | _ -> failwith "an empty clause has no refutation" in
    let theorem = Reflective_cnf.reconstruct ~control prepared (Clausal_refutation.Trimmed steps) in
    check "source evidence is neither downgraded nor given extra hypotheses"
      (grade theorem = World.classical && hypotheses theorem = [] && context theorem = []));
  run "model projection retains bounds and request failures" (fun () ->
    let request = control () in
    let descriptor = Reflective_cnf.create ~control:request ~signature (entry ()) in
    refused_with "indices outside the compiled dimension refuse"
      "clausal reflection: a literal index is outside the declared dimension"
      (fun () -> prepare request descriptor "([[Positive 3]] : cnf ℕ)");
    refused_with "an open source normal form cannot acquire a closed unsatisfiability proof"
      "clausal reflection: the normalized source CNF is open or foreign"
      (fun () -> prepare request descriptor "(unprovided : cnf ℕ)");
    let prepared = prepare request descriptor "([[Positive 0]; [Negative 0]] : cnf ℕ)" in
    refused_with "a theory lemma cannot replace propositional replay"
      "sat: the propositional certificate contains a theory lemma"
      (fun () -> Reflective_cnf.reconstruct ~control:request prepared
        (Clausal_refutation.Untrimmed [Engine_step.Lemma (n 2, [], Engine.Unit)]));
    let limited = Search_control.start {Search_control.default with max_steps = 1} in
    check "source preparation preserves the caller's finite allowance"
      (match prepare limited descriptor "([[]] : cnf ℕ)" with
       | _ -> false | exception Search_control.Resource_limit _ -> true);
    let too_wide = "([[" ^ String.concat ";" (List.init 129 (fun _ -> "Positive 0")) ^ "]] : cnf ℕ)" in
    refused_with "source proof depth is bounded before recursive clause construction"
      "clausal reflection: a source clause exceeds the bounded proof depth"
      (fun () -> prepare request descriptor too_wide);
    let stopped = ref false in
    let cancelled = Search_control.start {Search_control.default with cancelled = (fun () -> !stopped)} in
    stopped := true;
    check "cancellation propagates before source projection"
      (match prepare cancelled descriptor "([[]] : cnf ℕ)" with
       | _ -> false | exception Search_control.Cancelled -> true);
    let faulty = ref false and marker = Matching.Match_miss "foreign semantic callback" in
    let faulted = Search_control.start {Search_control.default with
        cancelled = (fun () -> if !faulty then raise marker else false)} in
    faulty := true;
    check "callback faults are not confused with semantic matching failures"
      (match Reflective_cnf.create ~control:faulted ~signature (entry ()) with
       | _ -> false | exception error -> error == marker));
  run "source projection descriptors do not retain registration origins" (fun () ->
    let watched = Weak.create 1 in
    let descriptor =
      let source = Source.make ~uri:"memory:///model-origin" ~version:0 (String.make 2_000_000 'x') in
      Weak.set watched 0 (Some source);
      Reflective_cnf.create ~control:(control ()) ~signature (entry ~origin:(Source.whole source) ()) in
    Gc.full_major (); Gc.full_major ();
    check "only logical evidence survives" (Weak.get watched 0 = None);
    ignore (Sys.opaque_identity descriptor));
  finish ()
