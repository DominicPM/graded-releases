(** The native SMT engine and the separately generated certificate checker
    exchange the same problem and certificate through their term codecs. *)
open Check

let () =
  run "the independent checker judges the engine's refutation" (fun () ->
      let module Generated = Graded_solvers.Smt_engine in
      let script = "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (U) U)(declare-const a U)\n\
                    (declare-const b U)(assert (= a b))(assert (not (= (f a) (f b))))(check-sat)\n" in
      let refuted = Solver_control.unbudgeted (fun () ->
          match Generated.Logic.SMT.SMTLIB.Solve.solve_script (Smt_solve.bytes_of script)
                  Generated.Logic.SMT.Engine.script_defaults with
          | Inr {answered_problem; answered_outcomes = [Refuted certificate]} ->
              (match answered_problem.queries with
               | [query] -> Some (Smt_independent.problem answered_problem query, certificate)
               | _ -> None)
          | Inr _ | Inl _ -> None) in
      match refuted with
      | None -> check "the engine refutes the script's one query" false
      | Some (problem, certificate) ->
          let verdict problem = Solver_control.unbudgeted (fun () ->
              (Smt_independent.check problem certificate).verdict) in
          match verdict problem with
          | Stale reason -> check reason false
          | Accepted | Refused | Failed _ as judged ->
              check "the refutation is accepted for its problem" (judged = Smt_independent.Accepted);
              check "and refused for the problem without its assertions"
                (verdict {problem with assertions = []} = Smt_independent.Refused));
  finish ()
