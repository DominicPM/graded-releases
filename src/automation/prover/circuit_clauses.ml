[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

let max_arity = 4

(* Structural tables: equal terms written apart share one entry. *)
module Terms = Hashtbl.Make (struct
  type t = term
  let equal = term_equal
  let hash = term_hash
end)

(* One row of a gate: the constructor arguments, read as truth values, and
   the evidence [⊢ r (g c₁ … cₙ)] when the row's output holds, or
   [⊢ ¬r (g c₁ … cₙ)] when it does not. *)
type row = {inputs : bool list; output : bool; evidence : thm}

type reflection = {
  carrier : simple_type;
  variable : term;
  cover : thm;  (* ⊢ x = first ∨ x = second *)
  asserted : thm;  (* {r x} ⊢ x = truth *)
  denied : thm;  (* {¬r x} ⊢ x = falsity *)
  truth : term;
  falsity : term;
  holds : thm;  (* ⊢ r truth *)
  fails : thm;  (* ⊢ ¬r falsity *)
  gates : row list option Terms.t;
}

type t = {
  syntax : Syntax_context.t;
  environment : Computation.environment;
  goal : Tactics.goal;
  control : Search_control.t;
  binders : thm option Terms.t;
  reflections : reflection option Terms.t;
  definitions : thm Terms.t;
  bindings : thm Terms.t;  (* each fresh variable's defining hypothesis *)
  expanded : unit Terms.t;
}

let create syntax (environment : Computation.environment) goal = {
  syntax; environment; goal; control = environment.algebra.control;
  binders = Terms.create 8; reflections = Terms.create 8; definitions = Terms.create 32;
  bindings = Terms.create 32; expanded = Terms.create 64;
}

let step reader = Search_control.step reader.control

(* Evidence the reader may build on: closed, constructive and of this
   request's signature. *)
let admissible reader theorem =
  Signature.admits reader.environment.algebra.signature theorem
  && World.leq (grade theorem) World.intuitionistic
  && hypotheses theorem = []

let absurd denial assertion = modus_ponens (not_elim denial) assertion

(* [⊢ p] when the closed proposition [p] computes to truth. *)
let compute reader proposition =
  step reader;
  Computation.protect_callbacks reader.environment @@ fun environment ->
  let goal = {reader.goal with Tactics.w = proposition; bound = World.intuitionistic;
              ctx = free_variables proposition; asl = []} in
  match Computation.compute_conversion environment goal [] proposition with
  | equation when alpha_equal (right_side (conclusion equation)) truth_term ->
      let theorem = from_equals_truth equation in
      if admissible reader theorem then Some theorem else None
  | _ -> None
  | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None

(* The truth value [r c] computes to, with its evidence. *)
let decide reader observation value =
  let proposition = make_application (observation, value) in
  match compute reader proposition with
  | Some evidence -> Some (true, evidence)
  | None ->
      Option.map (fun evidence -> false, evidence) (compute reader (make_negation proposition))

(* {1 Binder heads} *)

(* The equation [c a f = f a] among a theorem's conjuncts, at the type of
   [head]. *)
let reverse_application head theorem =
  let name, ty = destruct_constant head in
  let variables, statement = strip_forall (conclusion theorem) in
  match as_equation statement with
  | None -> None
  | Some (left, right) ->
      let quantified argument body =
        variables = []
        || (List.length variables = 2
            && List.for_all (fun variable -> alpha_equal variable argument || alpha_equal variable body) variables) in
      match strip_applications left, as_application right with
      | (Constant _ as constant, [argument; body]), Some (operator, operand)
        when is_variable argument && is_variable body && not (alpha_equal argument body)
             && alpha_equal operator body && alpha_equal operand argument
             && quantified argument body
             && fst (destruct_constant constant) = name ->
          Option.map (fun substitution -> instantiate_type_variables substitution theorem)
            (type_match_opt (type_of constant) ty [])
      | ((Variable _ | Constant _ | Application _ | Abstraction _), _), _ -> None

let binder reader head =
  match Terms.find_opt reader.binders head with
  | Some result -> result
  | None ->
      step reader;
      let result = match head with
        | Constant _ ->
            let name, _ = destruct_constant head in
            let definitions = reader.environment.definitions in
            List.find_map (fun theorem ->
                if not (admissible reader theorem) then None
                else List.find_map (reverse_application head) (conjuncts theorem))
              (definitions (name ^ ".simps") @ definitions (name ^ ".def"))
        | Variable _ | Application _ | Abstraction _ -> None in
      Terms.add reader.binders head result;
      result

(* [⊢ c a f = f a] at the given operands. *)
let instance equation argument body =
  let variables, statement = strip_forall (conclusion equation) in
  let pattern_argument, pattern_body = match strip_applications (left_side statement) with
    | _, [argument; body] -> argument, body
    | _ -> Internal_error.violated "a binder equation lost its shape" in
  let operand variable =
    if alpha_equal variable pattern_argument then argument
    else if alpha_equal variable pattern_body then body
    else Internal_error.violated "a binder equation quantifies another variable" in
  if variables = [] then
    instantiate_theorem [(argument, to_variable pattern_argument); (body, to_variable pattern_body)] equation
  else specialise_list (List.map operand variables) equation

let binds reader term =
  match strip_applications term with
  | (Constant _ as head), [_; _] -> Option.is_some (binder reader head)
  | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> false

(* A signal is a value worth naming: a proposition, or a value of a
   two-constructor enumeration. Other values, such as records of signals,
   are substituted, so that their projections compute. *)
let signal reader ty =
  type_equal ty prop_type || Option.is_some (Propositional_decision.enumeration_cases reader.syntax ty)

let definition reader ~bind term =
  match Terms.find_opt reader.definitions term with
  | Some theorem -> Some theorem
  | None ->
      match strip_applications term with
      | (Constant _ as head), [value; body] ->
          (match binder reader head with
           | None -> None
           | Some equation ->
               step reader;
               let reduce unfolded = match body with
                 | Abstraction _ -> transitivity unfolded (beta_conversion (right_side (conclusion unfolded)))
                 | Variable _ | Constant _ | Application _ -> unfolded in
               let theorem =
                 if not (signal reader (type_of value)) then reduce (instance equation value body)
                 else begin
                   let like = match body with
                     | Abstraction _ -> bound_variable body
                     | Variable _ | Constant _ | Application _ -> make_variable ("x", type_of value) in
                   let variable = bind ~like value in
                   let hypothesis = assumption (make_equation (variable, value)) in
                   Terms.replace reader.bindings variable hypothesis;
                   let argument = apply_to_theorem (apply_to_term head (sym hypothesis)) body in
                   transitivity argument (reduce (instance equation variable body))
                 end in
               Terms.add reader.definitions term theorem;
               Some theorem)
      | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None

(* {1 Reflections and gates} *)

let reflection reader observation =
  match Terms.find_opt reader.reflections observation with
  | Some result -> result
  | None ->
      step reader;
      let result = match observation with
        | Constant _ ->
            (match as_function_type (type_of observation) with
             | Some (carrier, codomain) when type_equal codomain prop_type ->
                 (match Propositional_decision.enumeration_cases reader.syntax carrier with
                  | None -> None
                  | Some cases ->
                      let variable, cover = destruct_forall (conclusion cases) in
                      let first = right_side (fst (destruct_disjunction cover))
                      and second = right_side (snd (destruct_disjunction cover)) in
                      (match decide reader observation first, decide reader observation second with
                       | Some (true, holds), Some (false, fails) ->
                           Some (first, holds, second, fails, variable, cases)
                       | Some (false, fails), Some (true, holds) ->
                           Some (second, holds, first, fails, variable, cases)
                       | _ -> None))
             | _ -> None)
        | Variable _ | Application _ | Abstraction _ -> None in
      let result = Option.map (fun (truth, holds, falsity, fails, variable, cases) ->
          let cover = specialise variable cases in
          let observe equation = apply_to_term observation equation in
          let reading = make_application (observation, variable) in
          let branch value on_truth on_falsity =
            let equation = assumption (make_equation (variable, value)) in
            if alpha_equal value truth then on_truth equation else on_falsity equation in
          let cases_of on_truth on_falsity =
            let left, right = destruct_disjunction (conclusion cover) in
            disj_cases cover (branch (right_side left) on_truth on_falsity)
              (branch (right_side right) on_truth on_falsity) in
          (* {r x} ⊢ x = truth: at falsity, r x reads as r falsity, refuted. *)
          let asserted = cases_of Fun.id (fun equation ->
              contradiction (make_equation (variable, truth))
                (absurd fails (equality_modus_ponens (observe equation) (assumption reading)))) in
          (* {¬r x} ⊢ x = falsity: at truth, r x holds against its denial. *)
          let denied = cases_of (fun equation ->
              contradiction (make_equation (variable, falsity))
                (absurd (assumption (make_negation reading))
                   (equality_modus_ponens (sym (observe equation)) holds))) Fun.id in
          {carrier = type_of variable; variable; cover; asserted; denied; truth; falsity; holds; fails;
           gates = Terms.create 8})
          result in
      Terms.add reader.reflections observation result;
      result

let rec rows reader observation reflection arity prefix gate =
  if arity = 0 then
    let applied = make_applications (gate, List.rev_map (fun input ->
        if input then reflection.truth else reflection.falsity) prefix) in
    Option.map (fun (output, evidence) -> [{inputs = List.rev prefix; output; evidence}])
      (decide reader observation applied)
  else
    match rows reader observation reflection (arity - 1) (true :: prefix) gate with
    | None -> None
    | Some positive ->
        Option.map (fun negative -> positive @ negative)
          (rows reader observation reflection (arity - 1) (false :: prefix) gate)

(* A gate's operator is a constant applied to closed parameters of other
   types, such as a class dictionary; its inputs are the remaining
   arguments, all of the carrier. *)
let operator reflection term =
  let head, arguments = strip_applications term in
  let rec split parameters = function
    | argument :: rest when not (type_equal (type_of argument) reflection.carrier)
                         && free_variables argument = [] ->
        split (argument :: parameters) rest
    | inputs -> make_applications (head, List.rev parameters), inputs in
  match head with
  | Constant _ ->
      let operator, inputs = split [] arguments in
      if List.length inputs <= max_arity
      && List.for_all (fun input -> type_equal (type_of input) reflection.carrier) inputs
      then Some (operator, inputs) else None
  | Variable _ | Application _ | Abstraction _ -> None

let gate reader observation reflection operator arity =
  match Terms.find_opt reflection.gates operator with
  | Some result -> result
  | None ->
      let result = rows reader observation reflection arity [] operator in
      Terms.add reflection.gates operator result;
      result

(* The most certified rewrites exposing the head of one atom's argument. *)
let unfold_limit = 100_000

(* [⊢ t = t'] when weak-head computation changes [t], so that a record
   projection or a function of more inputs than a gate exposes its
   operation. Each atom has its own rewrite bound: exceeding it leaves the
   atom opaque, while the request's own allowance, its memory budget and
   cancellation still propagate. *)
let unfold reader term =
  match fst (strip_applications term) with
  | Constant _ ->
      step reader;
      Computation.protect_callbacks reader.environment @@ fun environment ->
      let goal = {reader.goal with Tactics.w = make_equation (term, term); bound = World.intuitionistic;
                  ctx = free_variables term; asl = []} in
      let evaluator = Computation.evaluator ~limit:unfold_limit environment goal [] in
      (match Computation.evaluate_head evaluator term with
       | theorem when not (alpha_equal (right_side (conclusion theorem)) term)
                      && admissible reader theorem -> Some theorem
       | _ -> None
       | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None
       | exception Search_control.Resource_limit _ when Computation.exhausted evaluator -> None)
  | Variable _ | Application _ | Abstraction _ -> None

let decision reader atom =
  match as_application atom with
  | None -> None
  | Some (observation, term) ->
      match reflection reader observation with
      | None -> None
      | Some reflection ->
          step reader;
          let cover = instantiate_theorem [(term, to_variable reflection.variable)] reflection.cover in
          let excluded = make_negation atom in
          let branch case =
            let value = right_side case in
            let observed = apply_to_term observation (assumption case) in
            if alpha_equal value reflection.truth then
              left_disjunction (equality_modus_ponens (sym observed) reflection.holds) excluded
            else
              right_disjunction atom (not_intro (discharge atom
                  (absurd reflection.fails (equality_modus_ponens observed (assumption atom))))) in
          let left, right = destruct_disjunction (conclusion cover) in
          Some (disj_cases cover (branch left) (branch right))

(* {1 Clauses} *)

let literal sign atom = {Clause.sign; atom}

(* The two clauses of [Γ ⊢ a = b] between propositions. *)
let equivalence equation =
  let left, right = destruct_equation (conclusion equation) in
  let forward = lazy (absurd (assumption (make_negation right))
      (equality_modus_ponens equation (assumption left))) in
  let backward = lazy (absurd (assumption (make_negation left))
      (equality_modus_ponens (sym equation) (assumption right))) in
  [Clause.make [] [] [literal false left; literal true right] forward;
   Clause.make [] [] [literal true left; literal false right] backward]

(* A row's clause: some input differs from the row, or the output agrees.
   The input atoms are shared by every row. *)
let row_clause observation reflection head arguments readings atom row =
  let inputs = List.map2 (fun reading input -> literal (not input) reading) readings row.inputs in
  let theorem = lazy begin
    let at argument input =
      instantiate_theorem [(argument, to_variable reflection.variable)]
        (if input then reflection.asserted else reflection.denied) in
    let applied = List.fold_left2 (fun theorem argument input ->
        application_congruence theorem (at argument input))
        (reflexive head) arguments row.inputs in
    let observed = apply_to_term observation applied in
    if row.output then
      absurd (assumption (make_negation atom)) (equality_modus_ponens (sym observed) row.evidence)
    else absurd row.evidence (equality_modus_ponens observed (assumption atom))
  end in
  Clause.make [] [] (inputs @ [literal row.output atom]) theorem

(* A row reading one argument both ways is a tautology. *)
let consistent arguments row =
  let rec go = function
    | [] -> true
    | (argument, input) :: rest ->
        List.for_all (fun (other, value) -> value = input || not (alpha_equal argument other)) rest
        && go rest in
  go (List.combine arguments row.inputs)

let expand reader ~bind atom =
  step reader;
  if Terms.mem reader.expanded atom then []
  else begin
    Terms.add reader.expanded atom ();
    match as_application atom with
    | None -> []
    | Some (observation, term) ->
        match reflection reader observation with
        | None -> []
        | Some reflection ->
            match Terms.find_opt reader.bindings term with
            | Some hypothesis -> equivalence (apply_to_term observation hypothesis)
            | None ->
                match definition reader ~bind term with
                | Some theorem -> equivalence (apply_to_term observation theorem)
                | None ->
                    let rows = Option.bind (operator reflection term) (fun (head, arguments) ->
                        Option.map (fun rows -> head, arguments, rows)
                          (gate reader observation reflection head (List.length arguments))) in
                    match rows with
                    | None ->
                        (match unfold reader term with
                         | Some theorem -> equivalence (apply_to_term observation theorem)
                         | None -> [])
                    | Some (head, arguments, rows) ->
                        let readings = List.map (fun argument -> make_application (observation, argument)) arguments in
                        List.filter_map (fun row ->
                            step reader;
                            if consistent arguments row then
                              Some (row_clause observation reflection head arguments readings atom row)
                            else None) rows
  end
