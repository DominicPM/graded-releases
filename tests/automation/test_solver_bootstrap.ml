(** The bootstrap solver is an untrusted search engine. Its native execution
    must belong to one bounded request even before search fuel is examined. *)
open Graded
open Check

module Engine = Graded_solvers.Smt_engine
module Engine_problem = Engine.Logic.Propositional.SAT.Problem
module Engine_answer = Engine.Logic.Propositional.SAT.Certify

let n = Graded_rational.natural_of_small
let problem variables clauses : Engine_problem.problem_problem =
  {variable_count = n variables; clause_list = List.map (List.map (fun literal ->
       if literal > 0 then Engine.Positive (n (literal - 1)) else Engine.Negative (n (-literal - 1)))) clauses}

let solve control fuel problem =
  Solver_control.with_charge ~charge:(Search_control.charge control)
    (fun () -> Engine.solve (n fuel) problem)

let control steps = Search_control.start {Search_control.default with max_steps = steps}

(* The refusal of native work outside any request's scope. *)
let unscoped = "native solver: no work-control scope is installed"

let () =
  run "native execution always has an explicit request scope" (fun () ->
      let input = problem 1 [[1]] in
      invalid_with "an unscoped solve is refused" unscoped (fun () -> Engine.solve (n 1000) input);
      let request = control 100_000 in
      check "a scoped model search can complete"
        (match solve request 1000 input with Engine_answer.Sat [true] -> true | _ -> false);
      check "the solver charges the request" (Search_control.used request > 10);
      check "a refutation search returns a certificate, not a theorem"
        (match solve (control 100_000) 1000 (problem 1 [[1]; [-1]]) with
         | Engine_answer.Unsat (_ :: _) -> true | _ -> false);
      invalid_with "the completed scope retains no active request" unscoped Solver_control.step);

  run "initialization and search obey cancellation and work budgets" (fun () ->
      check "zero fuel cannot bypass the budget of a large initialization"
        (match solve (control 4) 0 (problem 1_000_000 []) with
         | _ -> false | exception Search_control.Resource_limit _ -> true);
      let polls = ref 0 in
      let request = Search_control.start {Search_control.default with
          cancelled = (fun () -> incr polls; !polls >= 8)} in
      check "native execution observes cancellation during initialization"
        (match solve request 1000 (problem 1000 []) with
         | _ -> false | exception Search_control.Cancelled -> true);
      invalid_with "exceptional exit clears the callback too" unscoped Solver_control.step;
      check "a fresh request still works after cancellation"
        (match solve (control 100_000) 1000 (problem 1 [[1]]) with Engine_answer.Sat [true] -> true | _ -> false));

  run "a scope charges each full batch, then its remainder, exactly once" (fun () ->
      let charges = ref [] in
      let record steps = charges := steps :: !charges in
      Solver_control.with_charge ~charge:record (fun () ->
          for _ = 1 to 2 * Solver_control.batch + 5 do Solver_control.step () done);
      check "full batches are charged as they fill and the remainder at exit"
        (List.rev !charges = [Solver_control.batch; Solver_control.batch; 5]);
      charges := [];
      fails_with "a failed action propagates" "native failure" (fun () ->
          Solver_control.with_charge ~charge:record (fun () -> Solver_control.step (); failwith "native failure"));
      check "and still charges its remainder" (!charges = [1]);
      fails_with "the remainder's charge cannot mask a failed action" "native failure" (fun () ->
          Solver_control.with_charge ~charge:(fun _ -> raise Exit) (fun () ->
              Solver_control.step (); failwith "native failure")));

  run "nested and concurrent scopes cannot reset or inherit another request" (fun () ->
      let outer = ref 0 and inner = ref 0 in
      Solver_control.with_charge ~charge:(fun steps -> outer := !outer + steps) (fun () ->
          Solver_control.with_charge ~charge:(fun steps -> inner := !inner + steps) Solver_control.step;
          Solver_control.step ());
      check "a nested solver charges its caller and itself, and its caller again after it" (!outer = 2 && !inner = 1);
      outer := 0;
      Solver_control.with_charge ~charge:(fun steps -> outer := !outer + steps) (fun () ->
          Solver_control.unbudgeted Solver_control.step);
      check "work with no budget of its own charges its caller's" (!outer = 1);
      (* A nested deadline, such as a solver run's under a request, holds. *)
      let stopped = Solver_control.with_charge ~charge:(fun steps -> outer := !outer + steps) (fun () ->
          match Solver_control.with_charge ~charge:(fun _ -> raise Exit) (fun () ->
              for _ = 1 to Solver_control.batch do Solver_control.step () done) with
          | () -> false
          | exception Exit -> true) in
      check "a nested scope's own hook stops its work" stopped;
      let child = Solver_control.with_charge ~charge:(fun steps -> outer := !outer + steps) (fun () ->
          Domain.spawn (fun () -> match Solver_control.step () with
              | _ -> false | exception Invalid_argument message -> message = unscoped)) in
      check "another domain does not inherit a request callback" (Domain.join child);
      let search () = Domain.spawn (fun () ->
          match solve (control 100_000) 1000 (problem 1 [[1]; [-1]]) with Engine_answer.Unsat _ -> true | _ -> false) in
      let first = search () and second = search () in
      check "independent native invocations own their mutable arrays" (Domain.join first && Domain.join second));

  run "completed scopes release captured request state" (fun () ->
      let weak = Weak.create 1 in
      let invoke () =
        let request = ref 0 in
        Weak.set weak 0 (Some request);
        Solver_control.with_charge ~charge:(fun steps -> request := !request + steps) Solver_control.step in
      invoke ();
      Gc.full_major ();
      check "the domain-local slot does not retain a completed callback" (Weak.get weak 0 = None));

  run "resource failures clear captured native request callbacks" (fun () ->
      List.iter (fun error ->
          let weak = Weak.create 1 in
          let invoke () =
            let request = ref (String.make 65536 'r') in
            Weak.set weak 0 (Some request);
            Solver_control.with_charge ~charge:(fun _ ->
                ignore (Sys.opaque_identity !request);
                raise error) Solver_control.step in
          check "the original resource or foreign error propagates"
            (match invoke () with _ -> false | exception actual -> actual == error);
          Gc.full_major (); Gc.full_major ();
          check "the failed request graph collects without resetting exception state"
            (not (Weak.check weak 0));
          invalid_with "no callback remains installed after the failure" unscoped Solver_control.step;
          let charges = ref 0 in
          Solver_control.with_charge ~charge:(fun steps -> charges := !charges + steps) Solver_control.step;
          check "the next invocation owns its own fresh callback" (!charges = 1))
        [Out_of_memory; Stack_overflow; Search_control.Cancelled;
         Work_budget.Exhausted; Failure "native work callback"; Sys.Break]);
  finish ()
