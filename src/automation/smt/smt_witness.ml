[@@@warning "+4"]

(* A match over the generated SMT engine's operators, sorts or certificate
   steps that recognises some constructors and refuses or passes over the
   rest is marked [@warning "-4"]: a constructor a later export adds falls to
   that catch-all, as it should. *)

open Kernel

module SMT = Graded_solvers.Smt_engine.Logic.SMT
module Table = SMT.Terms.Table
module Operator = SMT.Terms.Operator
module Basic = SMT.Certificate.Basic
module Value = SMT.Terms.Value
module Bv = SMT.BitVector.Theory.Operator

(* The outermost existential variables of a proposition, the outermost
   first, and the body under them. *)
let rec binders t = match Syntax.as_exists t with
  | Some (x, body) -> let xs, body = binders body in x :: xs, body
  | None -> [], t

(* The positions in order, each once: the engine's assertions are distinct. *)
let distinct positions =
  List.rev (List.fold_left (fun kept p -> if List.mem p kept then kept else p :: kept) [] positions)

(* [0 ≤ x] for a variable of a natural carrier, which quotation reads as
   an integer with no such fact, so that a model gives it a natural
   number. *)
let nonnegative carrier x = match carrier (type_of x) with
  | Some (c : Linear_arithmetic.ordered_carrier) when c.natural ->
      Some (Syntax.make_applications (c.at_most, [c.zero; x]))
  | _ -> None

(* The closed term of a variable's value in a model: a number as its
   carrier's numeral, a truth value as ⊤ or ⊥, a word as the literal of its
   value, and an element of an uninterpreted sort as another quoted term
   with that element in which no fresh variable occurs. *)
let witness quotation value fresh k x =
  let node = Smt_terms.node quotation k in
  match[@warning "-4"] value k with
  | None -> Error (Printf.sprintf "the model gives %s no value" (fst (Syntax.destruct_variable x)))
  | Some (Value.Number r) ->
      (match Smt_terms.denote quotation (Smt_terms.term quotation)
               {Table.operator = Operator.Numeral r; arguments = []; sort = node.Table.sort} with
       | term -> Ok term
       | exception (Failure reason | Kernel.Refused reason | Refusal.Refused reason) -> Error reason)
  | Some (Value.Word (width, value)) ->
      (match Smt_terms.denote quotation (Smt_terms.term quotation)
               {Table.operator = Operator.Bits (Bv.Constant (width, value)); arguments = []; sort = node.Table.sort} with
       | term -> Ok term
       | exception (Failure reason | Kernel.Refused reason | Refusal.Refused reason) -> Error reason)
  | Some (Value.Logical b) when type_equal (type_of x) prop_type ->
      Ok (if b then Syntax.truth_term else Syntax.falsity_term)
  | Some (Value.Element e) ->
      let closed t = not (List.exists (fun v -> is_free_in v t) fresh) in
      let rec find p =
        if p >= Smt_terms.size quotation then
          Error (Printf.sprintf "no closed term has the element the model gives %s"
                   (fst (Syntax.destruct_variable x)))
        else if p <> k && (Smt_terms.node quotation p).Table.sort = node.Table.sort
                && value p = Some (Value.Element e) && closed (Smt_terms.term quotation p)
        then Ok (Smt_terms.term quotation p)
        else find (p + 1) in
      find 2
  | Some _ -> Error (Printf.sprintf "the model's value of %s is not read as a term"
                       (fst (Syntax.destruct_variable x)))

let witnesses ~control ~signature ?arithmetic ?computation ?interfaces ~(search : Smt_route.search) facts
    (goal : Tactics.goal) =
  match binders goal.w with
  | [], _ -> Error "the goal is not an existential"
  | xs, body ->
      let premises = List.filter (fun t -> not (Syntax.is_forall t))
          (List.map (fun (_, th) -> conclusion th) goal.asl @ List.map conclusion facts) in
      let avoid = goal.w :: premises @ goal.ctx in
      let fresh = List.rev (List.fold_left (fun made x -> variant (made @ avoid) x :: made) [] xs) in
      let body = substitute (List.map2 (fun v x -> v, to_variable x) fresh xs) body in
      let context = fresh @ goal.ctx in
      let carrier = match arithmetic with
        | Some environment -> fun ty ->
            Result.to_option (Linear_arithmetic.ordered_carrier environment ~context ~bound:goal.bound ty)
        | None -> fun _ -> None in
      match Smt_route.machine_words ~control ~goal:{goal with ctx = context} ?computation ?interfaces
              (body :: premises) with
      | exception (Failure reason | Kernel.Refused reason | Refusal.Refused reason) -> Error reason
      | words ->
          let quotation = Smt_terms.create ~control ~signature ~carrier ~words () in
          let naturals = List.filter_map (nonnegative carrier) (fresh @ free_variables_of_list (premises @ [body])) in
          let asserted = premises @ [body] @ naturals in
          let positions = distinct (List.map (Smt_terms.quote quotation) asserted) in
          let variables = List.map (Smt_terms.quote quotation) fresh in
          let problem = Smt_terms.problem quotation positions in
          match search.explore problem with
          | Error spent -> Error ("the engine's search for witnesses stopped: " ^ spent)
          | Ok (Basic.Refuted _) -> Error "the engine refutes the body with the premises, so no witness satisfies it"
          | Ok (Basic.Unknown _) -> Error "the engine found no model of the body with the premises"
          | Ok (Basic.Model _ as outcome) ->
              let value k = Solver_control.with_charge ~charge:(Search_control.charge control) (fun () ->
                  SMT.Core.Solver.model_value outcome (Graded_rational.natural_of_index k)) in
              List.fold_right2 (fun k x found -> match found, witness quotation value fresh k x with
                  | Ok terms, Ok term -> Ok (term :: terms)
                  | (Error _ as refused), _ | _, (Error _ as refused) -> refused)
                variables fresh (Ok [])

let existential ~find attempt (goal : Tactics.goal) =
  match binders goal.w with
  | [], _ -> attempt goal
  | _ ->
      let unwitnessed reason =
        match attempt goal with
        | state -> state
        | exception (Failure message | Kernel.Refused message | Refusal.Refused message) -> Refusal.refuse (message ^ "; " ^ reason) in
      match find goal with
      | Error reason -> unwitnessed ("no witness: " ^ reason)
      | Ok witnesses ->
          let introduce = List.fold_right (fun v then_attempt -> Tactics.then_ (Tactics.exists_tac v) then_attempt)
              witnesses attempt in
          match introduce goal with
          | state -> state
          | exception (Failure message | Kernel.Refused message | Refusal.Refused message) -> unwitnessed ("the witnesses the model gives fail: " ^ message)
