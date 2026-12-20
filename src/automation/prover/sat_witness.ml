open Kernel
open Syntax

let refuse message = Refusal.refuse ("sat: " ^ message)

(* The values an entry takes: propositions, or the constructors of an
   enumeration in declared order. *)
type target = Truth | Values of term list | Naturals

(* An unknown: its variable, how many natural arguments it takes before its
   result, the result's type and the result's values. *)
type unknown = { variable : term; arguments : int; result : simple_type; target : target }

let candidates unknown = match unknown.target with
  | Truth -> [ truth_term; falsity_term ]
  | Values values -> values
  | Naturals -> invalid_arg "sat: the values of a natural unknown are read from its bounds first"

let unknown datatypes variable =
  let rec split ty k =
    match destruct_function_type ty with
    | argument, result when type_equal argument nat_type -> split result (k + 1)
    | _ -> k, ty
    | exception _ -> k, ty in
  let arguments, result = split (type_of variable) 0 in
  let entry target = Some { variable; arguments; result; target } in
  if type_equal result prop_type then entry Truth
  else if type_equal result nat_type then entry Naturals
  else match Datatype_registry.declared_at datatypes result with
    | Some (datatype : Datatype_registry.t)
      when datatype.constructors <> []
           && List.for_all (fun (c : Datatype_registry.constructor) -> c.arguments = []) datatype.constructors ->
        (match Matching.match_type datatype.ty result [] with
         | substitution ->
             entry (Values (List.map (fun (c : Datatype_registry.constructor) -> instantiate substitution c.constant)
                              datatype.constructors))
         | exception Matching.Match_miss _ -> None)
    | Some _ | None -> None

(* The leading existentials of a proposition whose variables are unknowns,
   and the body below them. *)
let unknowns datatypes proposition =
  let rec strip found proposition =
    if is_exists proposition then
      let variable, body = destruct_abstraction (operand proposition) in
      match unknown datatypes variable with
      | Some unknown -> strip (unknown :: found) body
      | None -> List.rev found, proposition
    else List.rev found, proposition in
  strip [] proposition

let closed_over unknowns body =
  List.for_all (fun free -> List.exists (fun unknown -> alpha_equal unknown.variable free) unknowns)
    (free_variables body)

let applies datatypes (goal : Tactics.goal) =
  match unknowns datatypes goal.w with
  | [], _ -> false
  | unknowns, body -> closed_over unknowns body

(* [t] with each subterm equal to [target] replaced by [replacement], a
   closed term, so that no variable is captured. *)
let rec replace target replacement t =
  if term_compare t target = 0 then replacement
  else if is_application t then
    let f, x = destruct_application t in
    let f' = replace target replacement f and x' = replace target replacement x in
    if f' == f && x' == x then t else make_application (f', x')
  else if is_abstraction t then
    let v, body = destruct_abstraction t in
    let body' = replace target replacement body in
    if body' == body then t else make_abstraction (v, body')
  else t

module Shapes = Map.Make (struct type t = term let compare = term_compare end)

let tactic ?conflicts ~control ~datatypes (env : Computation.environment) (goal : Tactics.goal) =
  let unknowns, body = unknowns datatypes goal.w in
  if unknowns = [] || not (closed_over unknowns body) then
    refuse "the goal is not an existential over finite tables whose body mentions nothing else";
  let unknowns = Array.of_list unknowns in
  let evaluator = Computation.evaluator env { goal with w = body } [] in
  let numerals = match Computation.numerals evaluator with
    | Some numerals -> numerals
    | None -> refuse "the natural numerals are not available to read a model's entries" in
  let one = Algebra_laws.operation env.algebra.signature ~resolve:env.algebra.resolve ~scope:[]
      (Algebra_laws.operations ^ "one_value") 1 nat_type in
  let index t =
    match Evaluation.natural_machine_value numerals t with
    | Some k -> Some k
    | None when alpha_equal t zero_term -> Some 0
    | None when Option.fold ~none:false ~some:(alpha_equal t) one -> Some 1
    | None -> None in
  (* A natural unknown ranges below the largest literal bound [v n̄ < r] of
     the body; its values are the literals, [1] written as the literal one. *)
  let literal j = match one with
    | Some one when j = 1 -> one
    | Some _ | None -> Evaluation.natural_machine_term numerals j in
  let rec bounds variable t found =
    let found = match strip_applications t with
      | Constant ({ name; _ }, _), [ _; bounded; r ]
        when name = Algebra_laws.order ^ "less" && alpha_equal (fst (strip_applications bounded)) variable ->
          (match index r with Some r -> max r found | None -> found)
      | _ -> found in
    if is_application t then
      let f, x = destruct_application t in bounds variable x (bounds variable f found)
    else if is_abstraction t then bounds variable (snd (destruct_abstraction t)) found
    else found in
  let unknowns = Array.map (fun unknown ->
      match unknown.target with
      | Naturals ->
          (match bounds unknown.variable body 0 with
           | 0 -> refuse ("the natural unknown " ^ Trace_printing.term unknown.variable
                          ^ " has no bound below a positive literal in the body")
           | size when size > Finite_domain.limit -> refuse "a natural unknown's bound is too large to search"
           | size -> { unknown with target = Values (List.init size literal) })
      | Truth | Values _ -> unknown) unknowns in
  (* The entry an application denotes: its unknown and its indices. *)
  let entry t =
    let head, arguments = strip_applications t in
    if not (is_variable head) then None
    else
      let rec find i =
        if i = Array.length unknowns then None
        else if alpha_equal unknowns.(i).variable head then
          if List.length arguments <> unknowns.(i).arguments then None
          else
            let indices = List.filter_map index arguments in
            if List.length indices = List.length arguments then Some (i, indices) else None
        else find (i + 1) in
      find 0 in
  (* The distinct entries a term mentions, in order of first occurrence. An
     unknown met otherwise, at an argument that is no natural literal or
     applied to too few arguments, cannot be tabulated. *)
  let rec occurrences t found =
    match entry t with
    | Some e -> if List.exists (fun (e', _) -> e' = e) found then found else found @ [ e, t ]
    | None ->
        let head, arguments = strip_applications t in
        if Array.exists (fun unknown -> alpha_equal unknown.variable head) unknowns then
          refuse ("an unknown is applied other than to natural literals, in " ^ Trace_printing.term t);
        if is_application t then
          let f, x = destruct_application t in
          occurrences x (occurrences f found)
        else if is_abstraction t then occurrences (snd (destruct_abstraction t)) found
        else (ignore arguments; found) in
  let normal = Finite_domain.normal env evaluator in
  (* Whether a closed proposition is [⊤] or [⊥]. *)
  let decide proposition =
    let value = right_side (conclusion (normal proposition)) in
    if alpha_equal value truth_term then true
    else if alpha_equal value falsity_term then false
    else refuse ("an instance of the body does not compute to ⊤ or ⊥: " ^ Trace_printing.term value) in
  (* The search problem, an untrusted finite-domain abstraction of the
     body: each entry has one proposition for each of its values, exactly
     one of them true, and each atom mentioning entries becomes the
     disjunction of the assignments to its entries at which it computes to
     [⊤]. Atoms of one shape, equal up to their entries, are decided once. *)
  let cases = Hashtbl.create 256 and named = Hashtbl.create 256 and constraints = ref [] in
  let case_variables ((i, _) as e) =
    match Hashtbl.find_opt cases e with
    | Some variables -> variables
    | None ->
        let values = Array.of_list (candidates unknowns.(i)) in
        let variables = Array.mapi (fun k _ ->
            let variable = make_variable (Printf.sprintf "case %d" (Hashtbl.length named), prop_type) in
            Hashtbl.replace named (fst (destruct_variable variable)) (e, k);
            variable) values in
        Hashtbl.replace cases e variables;
        let list = Array.to_list variables in
        let pairs = List.concat (List.mapi (fun k x ->
            List.filteri (fun l _ -> l > k) list |> List.map (fun y -> make_negation (make_conjunction (x, y)))) list) in
        constraints := make_disjunctions list :: pairs @ !constraints;
        variables in
  let decided = ref Shapes.empty in
  let rec assignments = function
    | [] -> [ [] ]
    | (_, _, values) :: rest ->
        let tails = assignments rest in
        List.concat (List.init (Array.length values) (fun k -> List.map (fun tail -> k :: tail) tails)) in
  let atom t =
    match occurrences t [] with
    | [] -> t
    | found ->
        let holes = List.mapi (fun n ((i, _), _) -> make_variable (Printf.sprintf "hole %d" n, unknowns.(i).result)) found in
        let shape = List.fold_left2 (fun shape (_, occurrence) hole -> replace occurrence hole shape) t found holes in
        let parts = List.map2 (fun ((i, _) as e, _) hole -> e, hole, Array.of_list (candidates unknowns.(i))) found holes in
        let truths = match Shapes.find_opt shape !decided with
          | Some truths -> truths
          | None ->
              let truths = List.filter (fun assignment ->
                  decide (substitute (List.map2 (fun (_, hole, values) k -> values.(k), to_variable hole)
                                        parts assignment) shape)) (assignments parts) in
              decided := Shapes.add shape truths !decided;
              truths in
        match truths with
        | [] -> falsity_term
        | _ -> make_disjunctions (List.map (fun assignment ->
            make_conjunctions (List.map2 (fun (e, _, _) k -> (case_variables e).(k)) parts assignment)) truths) in
  let rec abstract t =
    if is_conjunction t then let l, r = destruct_conjunction t in make_conjunction (abstract l, abstract r)
    else if is_disjunction t then let l, r = destruct_disjunction t in make_disjunction (abstract l, abstract r)
    else if is_implication t then let l, r = destruct_implication t in make_implication (abstract l, abstract r)
    else if is_negation t then make_negation (abstract (destruct_negation t))
    else if is_equation t && type_equal (type_of (left_side t)) prop_type then
      let l, r = destruct_equation t in make_iff (abstract l, abstract r)
    else atom t in
  (* The native search. Its answer is only a hint, to be checked; a
     refutation shows that the body has no model. *)
  let model =
    let problem = abstract body in
    let problem = make_conjunctions (problem :: !constraints) in
    let search = { Tactics.ctx = free_variables problem; asl = []; ambient = []; w = make_negation problem;
                   bound = World.classical } in
    match Resolution.propositional ~control
            ~refute:(fun clauses -> Propositional_sat.refute ?conflicts ~models:true ~control clauses)
            [] search with
    | exception Propositional_sat.Candidate model -> model
    | _ -> refuse "the body has no model, so no witness exists" in
  let entries = Array.map (fun _ -> Hashtbl.create 64) unknowns in
  List.iter (fun (atom, value) ->
      if value && is_variable atom then
        match Hashtbl.find_opt named (fst (destruct_variable atom)) with
        | Some ((i, indices), k) -> Hashtbl.replace entries.(i) indices (List.nth (candidates unknowns.(i)) k)
        | None -> ()) model;
  (* The table of an unknown below its first [depth] arguments, from the
     entries whose remaining indices are given. *)
  let combinator = match Datatype_registry.declared_at datatypes nat_type with
    | Some datatype -> datatype.eliminator.combinator
    | None -> refuse "the naturals have no registered case combinator to tabulate a witness" in
  let case_at alpha =
    let expected = make_function_type (alpha, make_function_type (make_function_type (nat_type, alpha),
                                                                   make_function_type (nat_type, alpha))) in
    match Matching.match_type (type_of combinator) expected [] with
    | substitution -> instantiate substitution combinator
    | exception Matching.Match_miss _ -> refuse "the case combinator of the naturals has an unexpected type" in
  let table unknown known =
    let default = List.hd (candidates unknown) in
    let rec at remaining known =
      if remaining = 0 then match known with (_, value) :: _ -> value | [] -> default
      else
        let alpha = List.fold_left (fun ty _ -> make_function_type (nat_type, ty)) unknown.result
            (List.init (remaining - 1) Fun.id) in
        let below i = at (remaining - 1) (List.filter_map (function
            | j :: rest, value when j = i -> Some (rest, value)
            | _ -> None) known) in
        let beyond = make_abstraction (make_variable ("n", nat_type), at (remaining - 1) []) in
        let size = List.fold_left (fun size -> function j :: _, _ -> max size (j + 1) | [], _ -> size) 0 known in
        let case = case_at alpha in
        let rec build i = if i = size then beyond
          else make_application (make_application (case, below i), build (i + 1)) in
        build 0 in
    at unknown.arguments known in
  let witnesses = Array.to_list (Array.mapi (fun i unknown ->
      table unknown (Hashtbl.fold (fun indices value known -> (indices, value) :: known) entries.(i) [])) unknowns) in
  let instance = substitute (List.map2 (fun witness unknown -> witness, to_variable unknown.variable)
                               witnesses (Array.to_list unknowns)) body in
  let proved =
    let theorem = match normal instance with
      | theorem -> theorem
      | exception (Failure message | Kernel.Refused message | Refusal.Refused message) ->
          refuse ("the witnesses read from the native model do not compute the body to ⊤: " ^ message) in
    if alpha_equal (right_side (conclusion theorem)) truth_term then Logic.from_equals_truth theorem
    else refuse "the witnesses read from the native model do not compute the body to ⊤" in
  let theorem = Logic.exists_chain goal.w witnesses proved in
  let theorem = Proof_state.certify env.algebra.signature goal ~operation:"sat" theorem in
  Tactics.accept_as "sat" theorem goal
