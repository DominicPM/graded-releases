(** The library's certifying CDCL solver exported to Rust with native
    naturals, lists, options and arrays.

    The target forbids array copies when exporting the certificate
    checker. The full Rust search still copies arrays. Exercise it on
    satisfiable and unsatisfiable instances and check the models it
    returns against the original clauses. *)
open Graded_codegen
open Check

let generate ?forbid_clones root =
  let generated = Solver_exports.sat ?forbid_clones [root] in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

let source (candidate : Native.candidate) =
  (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents

let () =
  run "the model check of a SAT answer runs natively" (fun () ->
      let candidate = generate "Logic.Propositional.SAT.Problem.accepts_model" in
      check "the model check is exported" (contains (source candidate) "pub fn accepts_model(");
      (* The assignment and the clauses are only read, so they are borrowed
         throughout. *)
      check "the assignment is borrowed" (contains (source candidate) "assignment: &VecDeque<bool>");
      check_eq "no value is copied" ~show:(fun clones -> String.concat ", " (List.map (fun (clone : Native.clone) ->
          clone.item ^ " " ^ clone.value) clones)) [] candidate.clones;
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn clause(literals: &[i64]) -> VecDeque<Literal<Natural>> {
    literals.iter().map(|&l| if l > 0 { Literal::Positive(n(l as u64 - 1)) }
        else { Literal::Negative(n((-l) as u64 - 1)) }).collect()
}
fn problem(variables: u64, clauses: &[&[i64]]) -> Problem {
    Problem { variable_count: n(variables), clause_list: clauses.iter().map(|c| clause(c)).collect() }
}
fn model(values: &[bool]) -> VecDeque<bool> {
    values.iter().copied().collect()
}
fn main() {
    // (x1 ∨ ¬x2) ∧ (x2 ∨ x3)
    let p = problem(3, &[&[1, -2], &[2, 3]]);
    assert!(accepts_model(p.clone(), &model(&[true, true, false])));
    assert!(accepts_model(p.clone(), &model(&[false, false, true])));
    assert!(!accepts_model(p.clone(), &model(&[false, true, false])));
    assert!(!accepts_model(p.clone(), &model(&[true, false, false])));
    assert!(!accepts_model(p, &model(&[true, true])));
    assert!(!accepts_model(problem(1, &[&[2]]), &model(&[true])));
    assert!(accepts_model(problem(2, &[]), &model(&[false, false])));
    assert!(!accepts_model(problem(0, &[&[]]), &model(&[])));
}
|} candidate);
  run "the SAT certificate checker copies no arrays" (fun () ->
      let candidate = generate "Logic.Propositional.SAT.Certify.certify" in
      check "the checker is exported" (contains (source candidate) "pub fn certify");
      check_eq "no array is copied" ~show:(fun clones -> String.concat ", " (List.map (fun (clone : Native.clone) ->
          clone.item ^ " " ^ clone.value ^ " " ^ clone.kind) clones)) []
        (List.filter (fun (clone : Native.clone) -> clone.array) candidate.clones));
  run "the certifying CDCL solver runs natively" (fun () ->
      let candidate = generate ~forbid_clones:false "Logic.Propositional.SAT.CDCL.Solver.solve" in
      check "the solver is exported" (contains (source candidate) "pub fn solve(");
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
use std::time::Instant;
fn problem(variables: u64, clauses: &[Vec<i64>]) -> Problem {
    Problem { variable_count: n(variables), clause_list: clauses.iter().map(|c| c.iter().map(|&l|
        if l > 0 { Literal::Positive(n(l as u64 - 1)) } else { Literal::Negative(n((-l) as u64 - 1)) }).collect()).collect() }
}
// Pigeon p sits in hole h as variable p * holes + h + 1.
fn pigeonhole(pigeons: i64, holes: i64) -> Vec<Vec<i64>> {
    let at = |p: i64, h: i64| p * holes + h + 1;
    let mut clauses: Vec<Vec<i64>> = (0..pigeons).map(|p| (0..holes).map(|h| at(p, h)).collect()).collect();
    for h in 0..holes { for p in 0..pigeons { for q in p + 1..pigeons { clauses.push(vec![-at(p, h), -at(q, h)]); } } }
    clauses
}
// Uniform random 3-SAT from a fixed linear congruential seed.
fn random_3sat(variables: u64, count: usize, seed: &mut u64) -> Vec<Vec<i64>> {
    let mut next = |bound: u64| { *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); (*seed >> 33) % bound };
    (0..count).map(|_| (0..3).map(|_| { let v = next(variables) as i64 + 1; if next(2) == 0 { v } else { -v } }).collect()).collect()
}
fn satisfies(model: &VecDeque<bool>, clauses: &[Vec<i64>]) -> bool {
    clauses.iter().all(|c| c.iter().any(|&l| model[(l.unsigned_abs() - 1) as usize] == (l > 0)))
}
// Some(Some(model)) for Sat, Some(None) for Unsat and None for Unknown.
fn run(variables: u64, clauses: &[Vec<i64>]) -> Option<Option<VecDeque<bool>>> {
    match solve(n(10_000_000), problem(variables, clauses)) {
        Answer::Sat(model) => Some(Some(model)),
        Answer::Unsat(_) => Some(None),
        Answer::Unknown => None,
    }
}
fn main() {
    assert_eq!(run(6, &pigeonhole(3, 2)), Some(None), "pigeonhole 3 into 2");
    assert_eq!(run(0, &[]), Some(Some(VecDeque::new())), "empty CNF");
    assert_eq!(run(1, &[vec![1], vec![]]), Some(None), "empty clause");
    let small = vec![vec![1, -2], vec![2, 3], vec![-1, -3], vec![-2, 3, 4]];
    match run(4, &small) {
        Some(Some(model)) => { assert_eq!(model.len(), 4); assert!(satisfies(&model, &small)); }
        _ => panic!("small satisfiable instance"),
    }
    let start = Instant::now();
    assert_eq!(run(30, &pigeonhole(6, 5)), Some(None), "pigeonhole 6 into 5");
    println!("pigeonhole 6 into 5: {:?}", start.elapsed());
    let mut seed = 2026;
    let instance = random_3sat(50, 210, &mut seed);
    let start = Instant::now();
    match run(50, &instance) {
        Some(Some(model)) => assert!(satisfies(&model, &instance)),
        Some(None) => (),
        None => panic!("random 3-SAT returned Unknown"),
    }
    println!("random 3-SAT, 50 variables, 210 clauses: {:?}", start.elapsed());
}
|} candidate);
  finish ()
