(** The generated CDCL engine alone and through the [sat] tactic's replay. *)
open Graded
module Json = Graded_wire.Json
module Program = Graded_solvers.Smt_engine
module Program_problem = Program.Logic.Propositional.SAT.Problem
module Program_answer = Program.Logic.Propositional.SAT.Certify
module Program_step = Program.Logic.Propositional.CNF.Proof.LRAT

type problem = { variables : int; clauses : int list list }

let small value = match Graded_rational.natural_index value with
  | Some small -> small
  | None -> failwith "a DIMACS number beyond the native integers"

let reason : Program.Logic.Propositional.CNF.DIMACS.dimacs_error -> string = function
  | MissingHeader offset -> Printf.sprintf "no header before offset %d" (small offset)
  | BadHeader offset -> Printf.sprintf "malformed header at offset %d" (small offset)
  | UnexpectedByte offset -> Printf.sprintf "unexpected byte at offset %d" (small offset)
  | VariableOutOfRange offset -> Printf.sprintf "undeclared variable at offset %d" (small offset)
  | UnterminatedClause offset -> Printf.sprintf "unterminated clause at offset %d" (small offset)
  | ClauseCount count -> Printf.sprintf "%d clauses read, not the number that the header declares" (small count)

let signed : Graded_rational.natural Program.literal -> int = function
  | Positive variable -> small variable + 1
  | Negative variable -> - (small variable + 1)

(* Reading examines each byte once and the problem takes each literal once,
   so both run under a work hook that charges nothing. *)
let read path =
  let contents = In_channel.with_open_bin path In_channel.input_all in
  let codes = List.init (String.length contents) (fun offset ->
      Graded_rational.natural_of_small (Char.code contents.[offset])) in
  let read () = match Program.Logic.Propositional.CNF.DIMACS.read (Program.Data.Bytes.Basic.of_list codes) with
    | Inl error -> Error error
    | Inr dimacs -> Ok (Program.Logic.Propositional.SAT.Program.problem_of dimacs) in
  match Solver_control.with_charge ~charge:ignore read with
  | Error error -> failwith (Printf.sprintf "%s: %s" path (reason error))
  | Ok problem -> {variables = small problem.variable_count; clauses = List.map (List.map signed) problem.clause_list}

let write path {variables; clauses} =
  Out_channel.with_open_bin path (fun output ->
      Printf.fprintf output "p cnf %d %d\n" variables (List.length clauses);
      List.iter (fun clause ->
          List.iter (fun literal -> Printf.fprintf output "%d " literal) clause;
          output_string output "0\n") clauses)

type replay =
  | Accepted of { grade : string; hypotheses : int; seconds : float }
  | Refused of { reason : string; seconds : float }
  | Unfinished of { seconds : float }

type answer =
  | Model of bool list
  | Refutation of { steps : Json.t; replay : replay option }
  | Unknown
  | Timeout

type run = { answer : answer; seconds : float; ticks : int; prepare_seconds : float }

let natural = Graded_rational.natural_of_small

exception Out_of_time

(* Run [work] under a work hook that counts its steps and stops the run at
   the harness deadline on [clock], checked every 65536 steps. *)
let monitored ~clock ~deadline work =
  let ticks = ref 0 in
  let charge steps =
    let before = !ticks in
    ticks := before + steps;
    if before lsr 16 <> !ticks lsr 16 && clock () > deadline then raise Out_of_time in
  let started = clock () in
  let result = match Solver_control.with_charge ~charge work with
    | value -> Some value
    | exception Out_of_time -> None in
  result, !ticks, clock () -. started

let satisfies (problem : problem) model =
  let values = Array.of_list model in
  Array.length values = problem.variables &&
  List.for_all (List.exists (fun literal ->
      if literal > 0 then values.(literal - 1) else not values.(- literal - 1))) problem.clauses

let statistics steps =
  let additions, lemmas, deletions, hints, literals = List.fold_left
      (fun (additions, lemmas, deletions, hints, literals) -> function
         | Program_step.Add (_, clause, hinted) ->
             additions + 1, lemmas, deletions, hints + List.length hinted, literals + List.length clause
         | Program_step.Lemma (_, clause, _) -> additions, lemmas + 1, deletions, hints, literals + List.length clause
         | Program_step.Delete identifiers -> additions, lemmas, deletions + List.length identifiers, hints, literals)
      (0, 0, 0, 0, 0) steps in
  Json.Object ["steps", Json.integer (List.length steps); "additions", Json.integer additions;
               "lemmas", Json.integer lemmas; "deleted", Json.integer deletions;
               "hints", Json.integer hints; "literals", Json.integer literals]

let native_literal literal =
  if literal > 0 then Program.Positive (natural (literal - 1)) else Program.Negative (natural (- literal - 1))

let engine ~clock ~fuel ~deadline (problem : problem) =
  let native = {Program_problem.variable_count = natural problem.variables;
                clause_list = List.map (List.map native_literal) problem.clauses} in
  let result, ticks, seconds = monitored ~clock ~deadline (fun () -> Program.solve (natural fuel) native) in
  let answer = match result with
    | None -> Timeout
    | Some (Program_answer.Sat model) -> Model model
    | Some (Program_answer.Unsat steps) -> Refutation {steps = statistics steps; replay = None}
    | Some Program_answer.Unknown -> Unknown in
  {answer; seconds; ticks; prepare_seconds = 0.}

let variable_name index = Printf.sprintf "x%d" (index + 1)

(* The instance's values from a model over the prepared atom numbering;
   variables absent from every clause are false. *)
let instance_model (problem : problem) prepared model =
  let values = Array.make problem.variables false in
  List.iteri (fun position value ->
      match Clausal_refutation.atom prepared position with
      | Some atom ->
          let name, _ = Syntax.destruct_variable atom in
          let index = int_of_string (String.sub name 1 (String.length name - 1)) - 1 in
          values.(index) <- value
      | None -> ()) model;
  Array.to_list values

let replay ~clock ~control ~clauses prepared certificate =
  let started = clock () in
  let elapsed () = clock () -. started in
  match Clausal_refutation.reconstruct ~control prepared certificate with
  | theorem ->
      let inputs = List.concat_map (fun clause -> Kernel.hypotheses (Clause.theorem clause)) clauses in
      let hypotheses = Kernel.hypotheses theorem in
      if Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term &&
         List.for_all (fun hypothesis -> List.exists (Kernel.alpha_equal hypothesis) inputs) hypotheses then
        Accepted {grade = World_name.name (Kernel.grade theorem); hypotheses = List.length hypotheses;
                  seconds = elapsed ()}
      else Refused {reason = "the replayed theorem is not falsity from the input assumptions"; seconds = elapsed ()}
  | exception Search_control.Cancelled -> Unfinished {seconds = elapsed ()}
  | exception Refusal.Refused {reason; _} -> Refused {reason; seconds = elapsed ()}
  | exception Control_exception.Resource_limit {message; _} ->
      Refused {reason = "resource limit: " ^ message; seconds = elapsed ()}

let tactic ~clock ~fuel ~deadline (problem : problem) =
  let atoms = Array.init problem.variables (fun index ->
      Kernel.make_variable (variable_name index, Kernel.prop_type)) in
  let atom literal =
    if literal > 0 then atoms.(literal - 1) else Syntax.make_negation atoms.(- literal - 1) in
  let control = Search_control.start {Search_control.default with
      max_steps = max_int; cancelled = (fun () -> clock () > deadline)} in
  let started = clock () in
  let clauses = List.map (fun clause ->
      let formula = if clause = [] then Syntax.falsity_term else Syntax.make_disjunctions (List.map atom clause) in
      Clause.of_thm [] [] (Conversion.assumption formula)) problem.clauses in
  let prepared = Clausal_refutation.prepare ~operation:"sat" ~control clauses in
  let prepare_seconds = clock () -. started in
  let result, ticks, seconds = monitored ~clock ~deadline (fun () ->
      Program.solve (natural fuel) (Clausal_refutation.problem prepared)) in
  let answer = match result with
    | None -> Timeout
    | Some (Program_answer.Sat model) -> Model (instance_model problem prepared model)
    | Some Program_answer.Unknown -> Unknown
    | Some (Program_answer.Unsat steps) ->
        (* The engine's default parameters trim the refutation, as for the tactic. *)
        let certificate = Clausal_refutation.Trimmed steps in
        Refutation {steps = statistics steps; replay = Some (replay ~clock ~control ~clauses prepared certificate)} in
  {answer; seconds; ticks; prepare_seconds}
