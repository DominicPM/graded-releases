[@@@warning "+4"]

open Kernel
open Syntax

type prepared = {
  equation : thm;
  unsatisfiable : term;
  refutation : Reflective_cnf.prepared;
  descriptor : Reflective_cnf.t;
}

let refuse message = Refusal.refuse ("clausal query: " ^ message)
let require condition message = if not condition then refuse message

let prepare ?limit environment ~equations ~bound ~dimension descriptor query =
  Computation.protect_callbacks environment @@ fun environment ->
  let signature = environment.Computation.algebra.signature in
  let control = environment.algebra.control in
  Search_control.poll control;
  require (dimension >= 0 && dimension <= max_int / 2) "the proposed index bound exceeds the native range";
  Quotation_bounds.check ~step:(fun () -> Search_control.step control) [query];
  require (free_variables query = [] && Signature.admits_term signature query)
    "the source query is open or foreign";
  Reflective_cnf.admit ~control ~signature ~bound descriptor;
  let unsatisfiable = Reflective_cnf.unsatisfiable descriptor in
  require (type_equal (type_of unsatisfiable) (make_function_type (type_of query, prop_type)))
    "the source query has another clause type";
  let frame = Tactics.mk_goal ~bound truth_term in
  let evaluator = Computation.evaluator ?limit environment frame equations in
  let equation = Computation.evaluate evaluator query in
  require (context equation = [] && hypotheses equation = []) "source query evaluation must be closed";
  require (alpha_equal (left_side (conclusion equation)) query) "evaluation returned another source query";
  let numerals = match Computation.numerals evaluator with
    | Some numerals -> numerals | None -> refuse "natural numeral evidence is unavailable" in
  let refutation = Reflective_cnf.prepare ~control ~signature ~bound ~numerals ~dimension descriptor
      (right_side (conclusion equation)) in
  {equation; unsatisfiable; refutation; descriptor}

let problem prepared = Reflective_cnf.problem prepared.refutation

let reconstruct ~control ~signature ~bound prepared certificate =
  Search_control.poll control;
  Reflective_cnf.admit ~control ~signature ~bound prepared.descriptor;
  require (Signature.admits signature prepared.equation
           && Signature.admits_term signature prepared.unsatisfiable)
    "prepared source evidence belongs to another signature";
  require (World.leq (grade prepared.equation) bound) "source evaluation exceeds the receiving grade";
  let refuted = Reflective_cnf.reconstruct ~control prepared.refutation certificate in
  let correspondence = Conversion.apply_to_term prepared.unsatisfiable prepared.equation
      |> Conversion.beta_rule in
  let result = equality_modus_ponens (Conversion.sym correspondence) refuted in
  let original = Matching.beta_norm (make_application
      (prepared.unsatisfiable, left_side (conclusion prepared.equation))) in
  Proof_state.certify signature (Tactics.mk_goal ~bound original)
    ~operation:"compact source CNF unsatisfiability" result
