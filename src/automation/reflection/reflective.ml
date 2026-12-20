[@@@warning "+4"]

(** The checked boundary between untrusted certificate search and proof. *)
open Kernel
open Syntax

type evidence_size = { nodes : int; labels : int }

module Definitions = Map.Make (String)

type t = {
  checker : term;
  interpretation : term;
  soundness : thm;
  equations : thm list;
  definitions : thm list Definitions.t;
  problem_type : simple_type;
  certificate_type : simple_type;
  equation_count : int;
  evidence_size : evidence_size;
}

type candidate = { problem : term; certificate : term; reification : thm }

let fail message = Refusal.refuse ("reflect: " ^ message)
let require condition message = if not condition then fail message

let admitted signature checker interpretation soundness equations =
  require (Signature.admits_term signature checker && Signature.admits_term signature interpretation)
    "the procedure uses declarations outside the computation signature";
  require (Signature.admits signature soundness)
    "the soundness theorem depends on declarations outside the computation signature";
  List.iter (fun theorem -> Work_budget.step ();
      require (Signature.admits signature theorem) "a computation equation belongs to another signature") equations

(* Public SDK callers receive the same finite evidence preflight as source
   registrations, even when no request work budget has been installed. *)
type evidence_node = Term of term | Type of simple_type
let bounded_syntax ?(initial = {nodes = 0; labels = 0}) values =
  let count = ref initial.nodes and labels = ref initial.labels and pending = ref [] in
  let add depth node =
    Work_budget.step ();
    incr count;
    if depth > 128 || !count > 100_000 then
      raise (Search_control.Resource_limit "reflection equations exceed 100000 syntax nodes or depth 128");
    pending := (depth, node) :: !pending in
  let label value =
    let size = String.length value in
    if size > 16 * 1024 * 1024 - !labels then
      raise (Search_control.Resource_limit "reflection equation labels exceed 16 MiB");
    labels := !labels + size in
  List.iter (fun value -> add 0 (Term value)) values;
  while !pending <> [] do
    Work_budget.step ();
    match !pending with
    | [] -> ()
    | (depth, node) :: rest ->
        pending := rest;
        let add node = add (depth + 1) node in
        match node with
        | Type (Type_variable name) -> label name
        | Type (Type_application (symbol, arguments, _)) ->
            label symbol.name; List.iter (fun ty -> add (Type ty)) arguments
        | Term (Variable { var_name = name; var_ty = ty; _ }) -> label name; add (Type ty)
        | Term (Constant (symbol, ty)) -> label symbol.name; add (Type ty)
        | Term (Application (left, right, _)) -> add (Term right); add (Term left)
        | Term (Abstraction (left, right, _)) -> add (Term right); add (Term (var_term left))
  done;
  {nodes = !count; labels = !labels}

let expected_statement checker interpretation =
  let problem_type, certificate_type =
    match as_function_type (type_of checker) with
    | Some (problem_type, rest) ->
        (match as_function_type rest with
         | Some (certificate_type, result) when type_equal result prop_type -> problem_type, certificate_type
         | _ -> fail "the checker must have type problem -> certificate -> prop")
    | None -> fail "the checker must have type problem -> certificate -> prop" in
  require (type_equal (type_of interpretation) (make_function_type (problem_type, prop_type)))
    "the interpretation must have type problem -> prop";
  let problem = make_variable ("reflect_problem", problem_type)
  and certificate = make_variable ("reflect_certificate", certificate_type) in
  let expected = make_iterated_forall ([problem; certificate],
      make_implication (make_applications (checker, [problem; certificate]),
                        make_application (interpretation, problem))) in
  problem_type, certificate_type, expected

let instantiate_soundness ~checker ~interpretation soundness =
  ignore (bounded_syntax [checker; interpretation; conclusion soundness]);
  let _, _, expected = expected_statement checker interpretation in
  let terms, types =
    try Matching.first_order [] (conclusion soundness) expected
    with Matching.Match_miss _ -> fail "the soundness theorem has no exact type instance for this interface" in
  require (terms = []) "the soundness theorem must not require term instantiation";
  let soundness = instantiate_type_variables types soundness in
  require (alpha_equal (conclusion soundness) expected)
    "the soundness theorem has no exact type instance for this interface";
  soundness

let equation_count initial equations =
  List.fold_left (fun count _ ->
      Work_budget.step ();
      require (count < 128) "more than 128 computation equations";
      count + 1) initial equations

let check_equations equations =
  List.iter (fun theorem -> Work_budget.step ();
      require (context theorem = [] && hypotheses theorem = []) "computation equations must be closed without hypotheses";
      let pending = ref [conclusion theorem] in
      while !pending <> [] do
        Work_budget.step ();
        match !pending with
        | [] -> ()
        | value :: rest ->
            pending := rest;
            (match as_forall value with
             | Some (_, body) -> pending := body :: !pending
             | None ->
                 match as_conjunction value with
                 | Some (left, right) -> pending := left :: right :: !pending
                 | None -> require (is_equation value)
                     "computation evidence must contain only unconditional equations")
      done) equations

(* The canonical names under which computation reads a constant's own
   equations. *)
let definition_suffixes = Computation.equation_suffixes

module Physical_terms = Hashtbl.Make (struct
  type t = term
  let equal = ( == )
  let hash = term_hash
end)

(* The walk follows shared syntax once, so its work is bounded by the size of
   the DAGs, not of their expansions, and charged step by step. *)
let checker_definitions ~definitions checker =
  let found = ref [] and met = Hashtbl.create 64 and seen = Physical_terms.create 256 in
  let pending = ref [checker] in
  let meet name =
    if not (Hashtbl.mem met name) then begin
      Hashtbl.add met name ();
      List.iter (fun suffix ->
          Work_budget.step ();
          match definitions (name ^ suffix) with
          | [] -> ()
          | theorems ->
              found := (name ^ suffix, theorems) :: !found;
              List.iter (fun theorem -> pending := conclusion theorem :: !pending) theorems)
        definition_suffixes
    end in
  while !pending <> [] do
    Work_budget.step ();
    match !pending with
    | [] -> ()
    | value :: rest ->
        pending := rest;
        if not (Physical_terms.mem seen value) then begin
          Physical_terms.add seen value ();
          match value with
          | Constant (symbol, _) -> meet symbol.name
          | Application (left, right, _) -> pending := left :: right :: !pending
          | Abstraction (_, body, _) -> pending := body :: !pending
          | Variable _ -> ()
        end
  done;
  List.rev !found

let find_constant wanted terms =
  let seen = Physical_terms.create 256 in
  let rec visit pending = match pending with
    | [] -> None
    | value :: rest when Physical_terms.mem seen value -> visit rest
    | value :: rest ->
        Work_budget.step ();
        Physical_terms.add seen value ();
        match value with
        | Constant (symbol, _) when wanted symbol -> Some symbol
        | Constant _ | Variable _ -> visit rest
        | Application (left, right, _) -> visit (left :: right :: rest)
        | Abstraction (_, body, _) -> visit (body :: rest) in
  visit terms

let create ?(equations = []) ?(definitions = []) ~signature ~checker ~interpretation ~soundness () =
  let equation_count = equation_count 0 equations in
  let evidence_size = bounded_syntax (checker :: interpretation :: conclusion soundness :: List.map conclusion equations) in
  check_equations equations;
  admitted signature checker interpretation soundness equations;
  require (free_variables checker = [] && free_variables interpretation = [])
    "the checker and interpretation must be closed";
  require (context soundness = [] && hypotheses soundness = [])
    "the soundness theorem must have no context or hypotheses";
  let problem_type, certificate_type, expected = expected_statement checker interpretation in
  require (alpha_equal (conclusion soundness) expected)
    "the soundness theorem must state forall p c. checker p c ==> interpretation p";
  List.iter (fun (_, theorems) -> List.iter (fun theorem -> Work_budget.step ();
      require (Signature.admits signature theorem) "an exported definition belongs to another signature") theorems)
    definitions;
  let definitions = List.fold_left (fun found (name, theorems) -> Definitions.add name theorems found)
      Definitions.empty definitions in
  {checker; interpretation; soundness; equations; definitions; problem_type; certificate_type; equation_count;
   evidence_size}

let add_equations ~signature procedure equations =
  let equation_count = equation_count procedure.equation_count equations in
  let evidence_size = bounded_syntax ~initial:procedure.evidence_size (List.map conclusion equations) in
  check_equations equations;
  (* Kernel terms and theorems in a sealed procedure are immutable. Their
     syntax accounting remains valid; nominal admission is checked again at
     the receiving signature, without retaining that signature in the result. *)
  admitted signature procedure.checker procedure.interpretation procedure.soundness procedure.equations;
  List.iter (fun theorem -> Work_budget.step ();
      require (Signature.admits signature theorem) "a computation equation belongs to another signature") equations;
  match equations with
  | [] -> procedure
  | _ -> {procedure with equations = equations @ procedure.equations; equation_count; evidence_size}

let of_soundness ?equations ~signature soundness =
  let variables, body = strip_forall (conclusion soundness) in
  let checker, interpretation = match variables with
    | [problem; certificate] ->
        (try
           let premise, result = destruct_implication body in
           let applied, c = destruct_application premise in
           let checker, p = destruct_application applied in
           let interpretation, p' = destruct_application result in
           require (alpha_equal p problem && alpha_equal c certificate && alpha_equal p' problem)
             "expected forall p c. checker p c ==> interpretation p";
           checker, interpretation
         with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> fail "expected forall p c. checker p c ==> interpretation p")
    | _ -> fail "expected forall p c. checker p c ==> interpretation p" in
  create ?equations ~signature ~checker ~interpretation ~soundness ()

let types procedure = procedure.problem_type, procedure.certificate_type
let interpretation procedure = procedure.interpretation
let equations procedure = procedure.equations
let definitions procedure = Definitions.bindings procedure.definitions

let admit signature procedure goal =
  admitted signature procedure.checker procedure.interpretation procedure.soundness procedure.equations;
  Tactics.admit "reflect" goal procedure.soundness

let reconstruct_with_check ~control ~signature check procedure candidate (goal : Tactics.goal) =
  Search_control.poll control;
  Search_control.observe control @@ fun () ->
  Proof_trace.span Proof_trace.Engine "reflection" ~detail:(fun () -> Trace_printing.summary goal.w) @@ fun () ->
  admit signature procedure goal;
  require (Signature.admits_term signature goal.w && Signature.admits_term signature candidate.problem
           && Signature.admits_term signature candidate.certificate)
    "the goal or candidate uses declarations outside the computation signature";
  require (type_equal (type_of candidate.problem) procedure.problem_type
           && type_equal (type_of candidate.certificate) procedure.certificate_type)
    "the candidate has the wrong problem or certificate type";
  require (free_variables_within goal.ctx candidate.problem && free_variables_within goal.ctx candidate.certificate)
    "the candidate uses variables outside the goal's context";
  require (Signature.admits signature candidate.reification)
    "the reification theorem depends on declarations outside the computation signature";
  let interpreted = make_application (procedure.interpretation, candidate.problem) in
  let equation = make_equation (goal.w, interpreted) in
  ignore (Proof_state.certify signature {goal with w = equation}
      ~operation:"reflect reification" candidate.reification);
  let checked = make_applications (procedure.checker, [candidate.problem; candidate.certificate]) in
  let accepted = check {goal with w = checked} checked in
  ignore (Proof_state.certify signature {goal with w = checked}
      ~operation:"reflect checker evidence" accepted);
  let sound = Logic.specialise_list [candidate.problem; candidate.certificate] procedure.soundness in
  let interpreted = Logic.modus_ponens sound accepted in
  let proved = equality_modus_ponens (Conversion.sym candidate.reification) interpreted in
  Proof_state.certify signature goal ~operation:"reflect" proved

let reconstruct ?limit (environment : Computation.environment) procedure candidate goal =
  let exported key = Option.value ~default:[] (Definitions.find_opt key procedure.definitions) in
  let environment = Computation.visible_only ~exported environment in
  let check checker_goal checked =
    let evaluation = Computation.compute_conversion ?limit environment checker_goal procedure.equations checked in
    require (Signature.admits environment.algebra.signature evaluation)
      "the checker computation depends on declarations outside the computation signature";
    require (alpha_equal (left_side (conclusion evaluation)) checked
             && alpha_equal (right_side (conclusion evaluation)) truth_term)
      "the certificate checker did not reduce to true";
    Logic.from_equals_truth evaluation in
  reconstruct_with_check ~control:environment.algebra.control ~signature:environment.algebra.signature
    check procedure candidate goal

let reconstruct_checked ~control ~signature procedure candidate ~checked goal =
  let check _ expected =
    require (context checked = [] && hypotheses checked = [])
      "checker evidence must be closed without hypotheses";
    require (Signature.admits signature checked) "checker evidence belongs to another signature";
    require (alpha_equal (conclusion checked) expected)
      "checker evidence does not prove this problem and certificate";
    checked in
  reconstruct_with_check ~control ~signature check procedure candidate goal

let tactic ?limit environment procedure candidate goal =
  Tactics.accept_as "reflect" (reconstruct ?limit environment procedure candidate goal) goal
