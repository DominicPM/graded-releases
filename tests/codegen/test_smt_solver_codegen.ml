(** Test the linked simplex solver and export its combination with CDCL
    to Rust and OCaml. Both clients run the same rational comparisons. *)
open Graded_codegen
open Check

let generate = Solver_exports.smt
let rational_tables = Solver_exports.rational_tables

(* The refusals of the export, as `constant: code` for refused recursion
   certificates and as `code: subject` for everything else, the subject
   being the text of the problem, without its code, up to its first comma
   or colon. *)
let refused_recursion (generated : Generation.t) =
  match generated.functional with
  | Some source -> List.sort compare (List.map (fun (constant, problems) -> Symbol_reference.name constant ^ ": "
      ^ String.concat "; " (List.map (fun (problem : Problem.t) -> Problem.code_name problem.code) problems)) source.recursion_problems)
  | None -> []

let other_refusals (generated : Generation.t) =
  List.sort compare (List.filter_map (fun (problem : Problem.t) ->
      if List.mem problem.code [Problem.IrDependency; Problem.FunctionalRecursion; Problem.RecursionProof] then None
      else
        let text = Problem.text problem in
        let prefix = Problem.code_name problem.code ^ ": " in
        let text = if String.starts_with ~prefix text
          then String.sub text (String.length prefix) (String.length text - String.length prefix) else text in
        (* The reason ends at its first clause; a path's [::] is part of it. *)
        let stop = List.fold_left (fun stop separator ->
            let rec find index =
              if index + String.length separator > String.length text then stop
              else if String.sub text index (String.length separator) = separator then min stop index
              else find (index + 1) in
            find 0) (String.length text) [", "; ": "] in
        Some (Problem.code_name problem.code ^ ": " ^ String.sub text 0 stop)) generated.problems)

(* The no-copy target rejects these updates to the CDCL state and its
   data structures. Keep the list exact so changes in ownership are visible. *)
let expected_arithmetic_recursion = []

let expected_arithmetic_other = [
  "export.ownership.clone: data::heap::keyed::basic::demote copies h";
  "export.ownership.clone: data::heap::keyed::basic::insert copies h";
  "export.ownership.clone: data::index_set::sparse::member copies s";
  "export.ownership.clone: data::index_set::stamp::mark copies s.marks";
  "export.ownership.clone: data::vector::pool::basic::push_to copies p.words";
  "export.ownership.clone: logic::propositional::sat::cdcl::analyse::basic::analyse copies s.arena";
  "export.ownership.clone: logic::propositional::sat::cdcl::analyse::basic::clear_analysis copies touched_2";
  "export.ownership.clone: logic::propositional::sat::cdcl::analyse::chain::chain copies s.arena";
  "export.ownership.clone: logic::propositional::sat::cdcl::analyse::chain::keep_clause copies s.touched";
  "export.ownership.clone: logic::propositional::sat::cdcl::analyse::learn::bump_analysed copies touched_2";
  "export.ownership.clone: logic::propositional::sat::cdcl::analyse::learn::flag_reason_side copies s.arena";
  "export.ownership.clone: logic::propositional::sat::cdcl::analyse::learn::mark_used copies s.touched";
  "export.ownership.clone: logic::propositional::sat::cdcl::analyse::minimise::minimise copies s.arena";
  "export.ownership.clone: logic::propositional::sat::cdcl::analyse::shrink::shrink_block copies s.arena";
  "export.ownership.clone: logic::propositional::sat::cdcl::incremental::assumptions::core copies s.assumptions";
  "export.ownership.clone: logic::propositional::sat::cdcl::inprocess::eliminate::basic::purge_from copies s.arena";
  "export.ownership.clone: logic::propositional::sat::cdcl::inprocess::reconstruct::bounds copies e";
  "export.ownership.clone: logic::propositional::sat::cdcl::inprocess::sweep::environment::local_clauses copies e.clause_references";
  "export.ownership.clone: logic::propositional::sat::cdcl::inprocess::sweep::lift::lift_steps copies arena_2";
  "export.ownership.clone: logic::propositional::sat::cdcl::proof::basic::add_lemma copies lg.certificates";
  "export.ownership.clone: logic::propositional::sat::cdcl::proof::basic::certificate copies lg.certificates";
  "export.ownership.clone: logic::propositional::sat::cdcl::propagate::basic::set_watch_word copies w.words";
  "export.ownership.clone: logic::propositional::sat::cdcl::state::clauses::discard copies arena_2";
  "export.ownership.clone: logic::propositional::sat::cdcl::state::trail::derive_unit copies arena_2"]

let source (candidate : Native.candidate) =
  (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents

let contains text part =
  let rec find index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || find (index + 1)) in
  find 0

(* The linked simplex solver checks the conjunction of x <= y and y < x.
   The generated formula clients below also test a satisfiable variant. *)
module Lra_native = struct
  open Graded_solvers.Lra
  open Algebra.LinearInequalities.Sparse.Certificate
  exception Stopped
  let n = Graded_rational.natural_of_small
  let q value =
    let magnitude = Graded_rational.from_integer (Graded_rational.integer_of_natural (n (abs value))) in
    if value < 0 then Graded_rational.negate magnitude else magnitude
  let form terms = Stdlib.List.map (fun (variable, coefficient) -> (n variable, q coefficient)) terms
  let atoms () = Linear_array.of_list
      [{form = form [(0, 1); (1, -1)]; strict = false; bound = q 0};
       {form = form [(0, -1); (1, 1)]; strict = true; bound = q 0}]
  let literals = [Positive (n 0); Positive (n 1)]
  let main () =
    let open Logic.Propositional.CNF.Verdict in
    check "the conjunction of x <= y and y < x is a conflict"
      (match refute (n 20) (n 2) (atoms ()) literals with Conflict _ -> true | _ -> false);
    check "a literal and its negation give a conflict"
      (match refute (n 20) (n 2) (atoms ()) [Positive (n 0); Negative (n 0)] with
       | Conflict _ -> true | _ -> false);
    check "a feasible conjunction gives no refutation"
      (match refute (n 20) (n 2) (atoms ()) [Positive (n 0)] with Unknown -> true | _ -> false);
    check "without fuel the conjunction is unknown"
      (match refute (n 0) (n 2) (atoms ()) literals with Unknown -> true | _ -> false)
  let run () =
    let calls = ref 0 in
    Solver_control.with_charge ~charge:(fun steps -> calls := !calls + steps) main;
    check "the solver charges its work to the hook" (!calls > 0);
    let built = Solver_control.unbudgeted atoms in
    invalid_with "a solver outside a work scope is refused"
      "native solver: no work-control scope is installed"
      (fun () -> refute (n 20) (n 2) built literals);
    check "a hook may stop the solver"
      (match Solver_control.with_charge ~charge:(fun _ -> raise Stopped)
               (fun () -> ignore (refute (n 20) (n 2) (atoms ()) literals)) with
       | () -> false
       | exception Stopped -> true)
end

(* Generate only the selected solver artefacts. *)
let run name test =
  let lra = Array.exists (( = ) "--lra") Sys.argv
  and lra_ocaml = Array.exists (( = ) "--lra-ocaml") Sys.argv in
  if (not lra && not lra_ocaml)
     || (lra && String.starts_with ~prefix:"the linear arithmetic" name)
     || (lra_ocaml && name = "the linear arithmetic solver runs natively in OCaml")
  then Check.run name test

let () =
  run "the rationals run natively as the runtime's exact rationals" (fun () ->
      let generated = generate ~tables:(rational_tables "graded_rational" "Rational") ["SmtClient.rational_probe"] in
      if not (Generation.successful generated) then
        failwith (String.concat "\n" (List.map Problem.text generated.problems));
      let candidate = Option.get generated.candidate in
      check "the runtime's zero and one are called" (contains (source candidate) "zero()"
        && contains (source candidate) "one()");
      Native_client.exact_rust ~client:{|fn q(numerator: i64, denominator: u64) -> graded_rational::Rational {
    graded_rational::Rational::new(numerator.into(), graded_rational::natural_of_small(denominator)).unwrap()
}
fn main() {
    assert_eq!(rational_probe(q(1, 2), q(3, 4)), q(-3, 1));
    assert_eq!(rational_probe(q(2, 1), q(1, 3)), q(-2, 3));
    assert_eq!(rational_probe(q(5, 7), q(10, 14)), q(1, 1));
}
|} candidate);
  run "the rationals run natively in OCaml as the runtime's exact rationals" (fun () ->
      let generated = generate ~backend:"ocaml" ~tables:(rational_tables ~constants:true "Graded_rational" "rational") ["SmtClient.rational_probe"] in
      if not (Generation.successful generated) then
        failwith (String.concat "\n" (List.map Problem.text generated.problems));
      let candidate = Option.get generated.candidate in
      check "the runtime's zero and one are its values" (contains (source candidate) "Graded_rational.zero\n"
        && contains (source candidate) "Graded_rational.one\n");
      Native_client.exact_ocaml ~client:{|open Graded
let q numerator denominator =
  Option.get (Graded_rational.make (Z.of_int numerator) (Graded_rational.natural_of_small denominator))
let () =
  assert (Graded_rational.equal (rational_probe (q 1 2) (q 3 4)) (q (-3) 1));
  assert (Graded_rational.equal (rational_probe (q 2 1) (q 1 3)) (q (-2) 3));
  assert (Graded_rational.equal (rational_probe (q 5 7) (q 10 14)) (q 1 1))
|} candidate);
  run "the linear arithmetic solver runs natively in OCaml" Lra_native.run;
  run "the linear arithmetic formula solver runs natively in OCaml" (fun () ->
      let generated = generate ~backend:"ocaml" ~tables:(rational_tables ~constants:true "Graded_rational" "rational")
          ["SmtClient.solve_rational_formula"] in
      if not (Generation.successful generated) then
        failwith (String.concat "\n" (List.map Problem.text generated.problems));
      Native_client.exact_ocaml ~client:{|open Graded
open Logic.Propositional.SAT.Certify
let n = Graded_rational.natural_of_small
let q x = Option.get (Graded_rational.make (Z.of_int x) (n 1))
let form terms = List.map (fun (i, x) -> n i, q x) terms
let atoms () = Persistent_array.of_list
    [{Algebra.LinearInequalities.Sparse.Certificate.form = form [(0, 1); (1, -1)]; strict = false; bound = q 0};
     {form = form [(0, -1); (1, 1)]; strict = true; bound = q 0}]
let decide p = solve_rational_formula (n 20) (n 2) (n 20) (atoms ()) p
let () =
  assert (match decide (And (Atom (n 0), Atom (n 1))) with Unsat _ -> true | _ -> false);
  match decide (And (Atom (n 0), Not (Atom (n 1)))) with
  | Sat a ->
      let value i = Option.get (Persistent_array.get a i) in
      assert (Graded_rational.less_equal (value 0) (value 1))
  | _ -> failwith "expected a model of x <= y"
|} (Option.get generated.candidate));
  run "the linear arithmetic solver runs natively where copies are allowed" (fun () ->
      let generated = generate ~forbid_clones:false ~tables:(rational_tables "graded_rational" "Rational") ["SmtClient.solve_rational_formula"] in
      if not (Generation.successful generated) then
        failwith (String.concat "\n" (List.map Problem.text generated.problems));
      let candidate = Option.get generated.candidate in
      Printf.printf "the exported arithmetic solver copies %d values, %d of them holding an array\n%!"
        (List.length candidate.clones)
        (List.length (List.filter (fun (clone : Native.clone) -> clone.array) candidate.clones));
      (* The comparison atoms of the library's examples over the variables x
         and y: atom 0 is x - y <= 0 and atom 1 is y - x < 0. Their
         conjunction is refuted; atom 0 with the negation of atom 1 has a
         model, which must satisfy x <= y. *)
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn q(numerator: i64) -> Rational { Rational::from_integer(numerator.into()) }
fn atoms() -> Vec<Constraint<Natural, Rational>> {
    let form = |terms: &[(u64, i64)]| terms.iter().map(|&(variable, coefficient)| (n(variable), q(coefficient))).collect();
    vec![Constraint { form: form(&[(0, 1), (1, -1)]), strict: false, bound: q(0) },
         Constraint { form: form(&[(0, -1), (1, 1)]), strict: true, bound: q(0) }]
}
fn atom(index: u64) -> Formula<Natural> { Formula::Atom(n(index)) }
fn not(p: Formula<Natural>) -> Formula<Natural> { Formula::Not(link1::Link::new(p)) }
fn and(p: Formula<Natural>, q: Formula<Natural>) -> Formula<Natural> { Formula::And(link1::Link::new(p), link1::Link::new(q)) }
fn main() {
    let solve = |p| solve_rational_formula(n(20), n(2), n(20), atoms(), p);
    assert!(matches!(solve(and(atom(0), atom(1))), Answer::Unsat(_)), "x <= y and y < x");
    match solve(and(atom(0), not(atom(1)))) {
        Answer::Sat(a) => assert!(graded_rational::less_equal(a[0].clone(), a[1].clone()), "a model of x <= y"),
        _ => panic!("x <= y without y < x is satisfiable"),
    }
}
|} candidate);
  run "the linear arithmetic solvers report exactly the pinned refusals" (fun () ->
      let generated = generate ~tables:(rational_tables "graded_rational" "Rational") ["Logic.SMT.Solver.solve_arithmetic"; "SmtClient.solve_rational_formula"] in
      check "the export does not yet succeed" (not (Generation.successful generated));
      check_eq "the refused recursion certificates" ~show:(String.concat "\n") expected_arithmetic_recursion
        (refused_recursion generated);
      check_eq "the other refusals" ~show:(String.concat "\n") expected_arithmetic_other (other_refusals generated));
  finish ()
