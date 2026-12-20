[@@@warning "+4"]

open Graded
open Kernel

type input = Projected of term | Direct of term
type t = { quotient : Source_quotient.t; operation : term; law : thm;
           inputs : input list; representative : term; result_type : simple_type; projected_result : bool; world : World.t }
let operation value = value.operation
let quotient value = value.quotient
let law value = value.law
let arguments value = value.inputs
let input = function Projected value | Direct value -> value
let inputs value = List.map input value.inputs
let argument_types value = List.map (function
    | Projected _ -> value.quotient.ty | Direct variable -> type_of variable) value.inputs
let representative value = value.representative
let result_type value = value.result_type
let projected_result value = value.projected_result
let helper value =
  let head, arguments = Syntax.strip_applications value.representative in
  let source_inputs = inputs value in
  let arity = List.length source_inputs in
  if List.length arguments < arity then None else
    let prefix = List.filteri (fun index _ -> index < List.length arguments - arity) arguments in
    let inputs = List.filteri (fun index _ -> index >= List.length arguments - arity) arguments in
    let helper = Syntax.make_applications (head, prefix) in
    (* Only a constant head can be an operation. *)
    match[@warning "-4"] head with
    | Constant _ when List.equal term_equal inputs source_inputs && List.is_empty (free_variables helper) -> Some helper
    | _ -> None

let create ?(world = World.intuitionistic) theory ~quotient ~operation ~law =
  let refuse message = Error [Problem.make Problem.QuotientOperation message] in
  match Source_quotient.validate ~world theory quotient with
  | Error problems -> Error problems
  | Ok () ->
      let signature = Theory.signature theory in
      if not (Signature.admits signature law && List.is_empty (context law)
          && List.is_empty (hypotheses law) && World.leq (grade law) (world)) then
        refuse "the representative equation is not closed and admitted in the selected signature and world"
      else try
        let variables, specialised = Logic.specialise_all_variables [] law in
        let left, right = Syntax.destruct_equation (conclusion specialised) in
        (* Any other argument is not a projection. *)
        let[@warning "-4"] argument = function
          | Application (projection, variable, _) when term_equal projection quotient.projection && is_variable variable -> Projected variable
          | variable when is_variable variable -> Direct variable
          | _ -> raise Exit in
        let head, arguments = Syntax.strip_applications left in
        let arity = List.length variables in
        if List.length arguments < arity then raise Exit;
        let prefix = List.filteri (fun index _ -> index < List.length arguments - arity) arguments in
        let projected = List.filteri (fun index _ -> index >= List.length arguments - arity) arguments in
        let actual_operation = Syntax.make_applications (head, prefix) in
        if not ((match[@warning "-4"] head with Constant _ -> true | _ -> false) && term_equal actual_operation operation
            && List.is_empty (free_variables operation) && Signature.admits_term signature operation
            && World.leq (term_support operation) (world)) then raise Exit;
        let inputs = List.map argument projected in
        let variables_used = List.map input inputs in
        if List.length (List.sort_uniq term_compare variables_used) <> arity ||
           not (List.equal term_equal (List.sort term_compare variables_used) (List.sort term_compare variables)) then raise Exit;
        (* Only a projection of the result is lifted. *)
        let[@warning "-4"] projected_result, representative = match right with
          | Application (projection, value, _) when term_equal projection quotient.projection -> true, value
          | value -> false, value in
        Ok {quotient; operation; law; inputs; representative; result_type = type_of right; projected_result; world}
      with Exit | Kernel.Refused _ | Refusal.Refused _ ->
        refuse "the theorem is not the exact operation applied to distinct projected or direct inputs"

(* The projection's representative is its own input: [∀p. q p = q p]. *)
let projection ?(world = World.intuitionistic) theory ~quotient =
  let representative = make_variable ("representative",
      fst (Syntax.destruct_function_type (type_of quotient.Source_quotient.projection))) in
  create ~world theory ~quotient ~operation:quotient.projection
    ~law:(Logic.generalise representative (reflexivity (make_application (quotient.projection, representative))))

let is_projection value =
  term_equal value.operation value.quotient.projection && value.projected_result
  && match value.inputs with
  | [Direct input] -> term_equal value.representative input
  | [] | [Projected _] | _ :: _ :: _ -> false

let validate ?(world = World.intuitionistic) theory value =
  if not (World.equal world value.world) then
    Error [Problem.make Problem.QuotientOperation "the representative equation belongs to another selected world"]
  else
    Result.bind (create ~world theory ~quotient:value.quotient ~operation:value.operation ~law:value.law) (fun current ->
        if List.equal (fun first second -> match first, second with
        | Projected a, Projected b | Direct a, Direct b -> term_equal a b
        | (Projected _ | Direct _), _ -> false) current.inputs value.inputs
           && term_equal current.representative value.representative
           && type_equal current.result_type value.result_type && current.projected_result = value.projected_result
        then Ok () else Error [Problem.make Problem.QuotientOperation "the representative equation changed"])
