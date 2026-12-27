[@@@warning "+4"]

(** Propositional search proposes certificates; shared kernel replay checks them. *)
open Kernel

module Engine = Graded_solvers.Smt_engine
module Engine_problem = Engine.Logic.Propositional.SAT.Problem
module Engine_answer = Engine.Logic.Propositional.SAT.Certify
module Engine_step = Engine.Logic.Propositional.CNF.Proof.LRAT
let default_conflicts = 10_000
let refuse message = Refusal.refuse ("sat: " ^ message)
let require condition message = if not condition then refuse message

type prepared = Clausal_refutation.prepared
let prepare ~control clauses = Clausal_refutation.prepare ~operation:"sat" ~control clauses
let problem = Clausal_refutation.problem
let reconstruct ~control prepared certificate = Clausal_refutation.reconstruct ~control prepared certificate

(* The most entries of a printed counterexample. *)
let shown_literals = 16

(* A candidate model as the literals it makes true over the atoms [shown]
   admits, in atom order: the source atoms, not the clausifier's fresh
   definitional names. *)
let counterexample ~shown prepared model =
  let literals = List.concat (List.mapi (fun index value ->
      match Clausal_refutation.atom prepared index with
      | Some atom when shown atom ->
          [Trace_printing.term (if value then atom else Syntax.make_negation atom)]
      | _ -> []) model) in
  match literals with
  | [] -> ""
  | _ ->
      let count = List.length literals in
      let listed = List.filteri (fun index _ -> index < shown_literals) literals in
      ": " ^ String.concat ", " listed ^
      (if count > shown_literals then Printf.sprintf ", and %d more" (count - shown_literals) else "")

exception Candidate of (term * bool) list

let refute ?(conflicts = default_conflicts) ?(shown = fun _ -> true) ?(models = false) ~control clauses =
  Mechanism_usage.(note_engine Sat_engine);
  require (conflicts >= 0) "conflicts must be nonnegative";
  Search_control.observe control @@ fun () ->
  let prepared = prepare ~control clauses in
  let tracing = Search_control.tracing control in
  if tracing then begin
    let count, units = List.fold_left (fun (count, units) clause ->
        Search_control.step control;
        count + 1, units + (match clause with [_] -> 1 | _ -> 0))
        (0, 0) (problem prepared).Engine_problem.clause_list in
    Search_control.report control ~engine:"sat"
      (Printf.sprintf "native SAT input: %d clauses, %d units" count units)
  end;
  let before = Search_control.used control in
  (* Each step of the search loop counts a search step at its head, and the
     scope charges its count at least every batch, so a bound of a batch more
     steps than the request has left never binds: the request's steps and the
     conflicts bound the search. *)
  let remaining = Search_control.maximum_steps control - before in
  let bound = if remaining > max_int - Solver_control.batch then max_int else remaining + Solver_control.batch in
  let natural = Graded_rational.natural_of_small in
  let candidate = Solver_control.with_charge ~charge:(Search_control.charge control) (fun () ->
      Engine.solve_within (natural bound) (natural conflicts) (problem prepared)) in
  match candidate with
  | Engine_answer.Unsat steps ->
      let work = Search_control.used control - before in
      if tracing then begin
        let additions, learned, deletions = List.fold_left (fun (additions, learned, deletions) step ->
            Search_control.step control;
            match step with
            | Engine_step.Add (_, literals, _) ->
                additions + 1, learned + (if List.is_empty literals then 0 else 1), deletions
            | Engine_step.Delete _ -> additions, learned, deletions + 1
            | Engine_step.Lemma _ -> additions, learned, deletions) (0, 0, 0) steps in
        Search_control.report control ~engine:"sat"
          (Printf.sprintf "native SAT candidate: %d additions, %d nonempty learned clauses, %d deletion steps; %d monitored steps"
             additions learned deletions work)
      end;
      (* The engine runs with its default parameters, which trim the refutation. *)
      let theorem = reconstruct ~control prepared (Clausal_refutation.Trimmed steps) in
      if tracing then Search_control.report control ~engine:"sat" "kernel replay accepted the native refutation";
      theorem
  | Engine_answer.Sat model when models ->
      raise (Candidate (List.concat (List.mapi (fun index value ->
          match Clausal_refutation.atom prepared index with
          | Some atom -> [atom, value]
          | None -> []) model)))
  | Engine_answer.Sat model ->
      refuse ("the propositional abstraction has a candidate model" ^ counterexample ~shown prepared model)
  | Engine_answer.Unknown ->
      refuse (Printf.sprintf
                "native search found no answer within its limit of %d conflicts; \
                 raise it with sat (conflicts n)" conflicts)

let tactic ?conflicts ~control ~signature ?dictionaries ?inhabitant ?decision ?circuits facts goal =
  Mechanism_usage.(note_engine Sat_engine);
  Search_control.observe control @@ fun () ->
  Option.iter (fun conflicts -> require (conflicts >= 0) "conflicts must be nonnegative") conflicts;
  ignore (Proof_state.start signature goal);
  List.iter (fun fact ->
      Search_control.step control;
      require (Signature.admits signature fact) "a supplied fact belongs to another signature") facts;
  (* Counterexamples name only atoms over the goal's own variables. *)
  let known = List.sort_uniq Kernel.term_compare
      (goal.Tactics.ctx @ Kernel.free_variables_of_list
         (goal.w :: List.map (fun (_, fact) -> Kernel.conclusion fact) goal.asl @
          List.map Kernel.conclusion facts)) in
  let shown atom = Kernel.free_variables_within known atom in
  let constructive goal =
    Iprover.iprover ~depth:0 ~control ?dictionaries ?inhabitant facts
      {goal with Tactics.bound = World.intuitionistic} in
  let exception Constructive_fallback of string in
  let native goal =
    let decide term =
      let theorem = match decision with Some decide -> decide term | None -> None in
      match theorem with
      | Some theorem -> theorem
      | None when World.leq World.classical goal.Tactics.bound -> Schemas.lem term
      | None -> raise (Constructive_fallback
          (Printf.sprintf "grade C exceeds the goal's grade %s; no constructive decision for %s"
             (World_name.name goal.Tactics.bound) (Trace_printing.term term))) in
    Resolution.propositional ~control ~decision:decide ?circuits
      ~refute:(fun clauses -> refute ?conflicts ~shown ~control clauses) facts goal in
  let result = match native goal with
    | result -> result
    | exception Constructive_fallback message ->
        Tactics.orelse constructive (fun _ -> Refusal.refuse_as Grade_exceeded ("sat: " ^ message)) goal in
  match result with
  | [], justify ->
      let theorem = Proof_state.certify signature goal ~operation:"sat" (justify []) in
      Tactics.accept_as "sat" theorem goal
  | _ -> refuse "propositional search left an unresolved goal"
