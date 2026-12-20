[@@@warning "+4"]

open Graded
open Kernel
open Syntax
module P = Native_array_package

type kind = P.role
type law = {role : kind; operation : term; evidence : thm list}
type t = {kind : kind; source : term; array : simple_type; arity : int; evidence : thm list}
type catalogue = law list

let kind operation = operation.kind
let source operation = operation.source
let array operation = operation.array
let arity operation = operation.arity
let evidence operation = operation.evidence
let none = []
let bound catalogue = catalogue <> []
let laws catalogue = List.concat_map (fun (law : law) -> law.evidence) catalogue
let operands = function P.Length -> 1 | Index | Push | Make -> 2 | Update | Fold -> 3

exception Refused of Source.range option * string
exception Mapping_entry_problems of Problem.t list

let check control signature bound origin theorem =
  Search_control.step control;
  if not (List.is_empty (hypotheses theorem) && List.is_empty (context theorem)
          && Signature.admits signature theorem && World.leq (grade theorem) bound) then
    raise (Refused (origin, "array law evidence is open, foreign or unavailable in the selected world"))

let create ?control ?(world = World.intuitionistic) theory mappings =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let context = Mapping_entry.context ~control ~world theory in
  let signature = Theory.signature theory in
  match Mapping_array.views context mappings with
  | Error problems -> Error problems
  | Ok views ->
  try
    let laws = List.concat_map (fun view ->
        let entry = Mapping_array.entry view in
        (* Indexing answers in the option the backend presents natively. *)
        (match entry.none, entry.some, P.find entry Index with
         | Some none, Some some, Some _ ->
             (* An option presentation is the only one that fits. *)
             (match Mapping_presentation.find context mappings (type_of none) with
              | Ok (Some presentation) when Native_datatype_package.is_option_of ~none ~some presentation -> ()
              | Ok _ -> raise (Refused (entry.origin,
                  "the array index law's absent and present values are not those of the selected option presentation"))
              | Error problems -> raise (Mapping_entry_problems problems))
         | _ -> ());
        List.map (fun (law : P.law) ->
            let evidence = [law.theorem; law.definition; entry.evidence] in
            List.iter (check control signature world law.origin) evidence;
            {role = law.role; operation = P.operation law; evidence}) entry.laws) views in
    List.iter (fun law ->
        if List.length (List.filter (fun other -> term_equal other.operation law.operation) laws) > 1 then
          raise (Refused (None, "two selected array presentations bind the same operation"))) laws;
    Ok laws
  with
  | Refused (primary, message) -> Error [Problem.make ?primary Problem.ArrayLaw message]
  | Mapping_entry_problems problems -> Error problems
  | Kernel.Refused message | Refusal.Refused message -> Error [Problem.make Problem.ArrayLaw message]

let validate ?control ?world theory mappings catalogue =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Result.bind (create ~control ?world theory mappings) (fun current ->
      if List.equal (fun left right -> left.role = right.role && term_equal left.operation right.operation
                     && List.equal (fun a b -> compare_thm a b = 0) left.evidence right.evidence) current catalogue
      then Ok ()
      else Error [Problem.make Problem.ArrayLaw "array operations differ from their current checked reconstruction"])

(* Only a function type has a result to descend into. *)
let[@warning "-4"] rec function_type ty = match ty with
  | Type_application (symbol, [argument; result], _) when symbol_equal symbol function_symbol ->
      let arguments, result = function_type result in argument :: arguments, result
  | _ -> [], ty

let match_call ?control ?(allow_partial = false) catalogue term =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  (* Only a constant head can be taken apart here. *)
  match[@warning "-4"] strip_applications term with
  | (Constant (symbol, _) as head), arguments ->
      List.find_map (fun law ->
          Search_control.step control;
          match law.operation with
          | Constant (bound, _) when symbol_equal bound symbol
                                  && (List.length arguments = operands law.role
                                      || (allow_partial && List.length arguments < operands law.role)) ->
              (match type_match_opt (type_of law.operation) (type_of head) [] with
               | None -> None
               | Some instance ->
                   let source = instantiate instance law.operation in
                   if not (term_equal source head) then None else
                   let parameters, result = function_type (type_of source) in
                   let array = match parameters with
                     | [] -> result
                     | _ when law.role = Make -> result
                     | [_; _; array] when law.role = Fold -> array
                     | array :: _ -> array in
                   Some ({kind = law.role; source; array; arity = operands law.role; evidence = law.evidence}, arguments))
          | _ -> None) catalogue
  | _ -> None
