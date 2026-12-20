[@@@warning "+4"]

open Graded
open Kernel

type kind = Value | Recursive | Nested
type observation = {constant : term; name : string; position : int; indices : simple_type list;
                    result : simple_type; kind : kind}
type t = {ty : simple_type; observations : observation list; unfold : term; unfold_simps : thm list;
          coinduct : thm; state_ty : simple_type; layer_ty : simple_type}

let entry theory symbol =
  (* Only a type application can be this codata type. *)
  List.find_map (fun (_, (codata : Codata_registry.t)) -> match[@warning "-4"] codata.ty with
      | Type_application (declared, _, _) when symbol_equal symbol declared -> Some codata
      | _ -> None) (Codata_registry.entries (Theory.syntax theory).codata)

let rec domains count ty =
  if count = 0 then [], ty else
  let domain, range = Syntax.destruct_function_type ty in
  let rest, result = domains (count - 1) range in domain :: rest, result

(* The package's own reading of an observation's index arguments. *)
(* Only a function type has a result to descend into. *)
let[@warning "-4"] rec function_domains ty = match ty with
  | Type_application (symbol, [domain; range], _) when symbol_equal symbol Syntax.function_symbol ->
      let rest, result = function_domains range in domain :: rest, result
  | _ -> [], ty

let instance (codata : Codata_registry.t) theta =
  let observations = List.mapi (fun position (observation : Codata_registry.observation) ->
      let constant = instantiate theta observation.constant in
      let kind, count = match observation.result with
        | Codata_spec.Value _ -> Value, 0
        | Recursive indices -> Recursive, List.length indices
        | Nested {body; _} -> Nested, List.length (fst (function_domains body)) in
      let indices, result = domains count (snd (Syntax.destruct_function_type (type_of constant))) in
      {constant; name = Ident.basename observation.name; position; indices; result; kind}) codata.observations in
  {ty = substitute_types theta codata.ty; observations; unfold = instantiate theta codata.unfold;
   unfold_simps = List.map (instantiate_type_variables theta) codata.unfold_simps;
   coinduct = instantiate_type_variables theta codata.coinduct; state_ty = codata.state_ty; layer_ty = codata.layer_ty}

let declared theory ty = match ty with
  | Type_application (symbol, _, _) -> Option.map (fun codata -> instance codata []) (entry theory symbol)
  | Type_variable _ -> None

let find theory ty = match ty with
  | Type_application (symbol, _, _) ->
      Option.map (fun (codata : Codata_registry.t) -> instance codata (Syntax.type_match codata.ty ty [])) (entry theory symbol)
  | Type_variable _ -> None

(* Only a constant is registered here. *)
let[@warning "-4"] observation theory constant = match constant with
  | Constant (symbol, ty) ->
      (match Syntax.as_function_type ty with
       | None -> None
       | Some (observed, _) ->
           Option.bind (find theory observed) (fun codata ->
               Option.map (fun observation -> codata, observation)
                 (List.find_opt (fun (observation : observation) -> match observation.constant with
                      | Constant (other, _) -> symbol_equal symbol other && term_equal constant observation.constant
                      | _ -> false) codata.observations)))
  | _ -> None

let observe theory term =
  (* Only a constant head can be taken apart here. *)
  match[@warning "-4"] Syntax.strip_applications term with
  | (Constant _ as head), value :: indices ->
      Option.bind (observation theory head) (fun (codata, (observation : observation)) ->
          if List.compare_lengths indices observation.indices = 0 then Some (codata, observation, value, indices) else None)
  | _ -> None

(* Only a constant is registered here. *)
let[@warning "-4"] mapping theory constant = match constant with
  | Constant (symbol, ty) ->
      let rec within (mapping : Codata_registry.mapping) = match mapping.constant with
        | Constant (other, declared) when symbol_equal symbol other ->
            let theta = Syntax.type_match declared ty [] in
            (* A function layer's equations include those of its
               component's map, which is presented as a component. *)
            let own equation = match Syntax.strip_applications (Syntax.left_side (snd (Syntax.strip_forall (conclusion equation)))) with
              | Constant (head, _), _ -> symbol_equal head symbol
              | _ -> false in
            Some (List.map (instantiate_type_variables theta) (List.filter own mapping.equations))
        | _ -> List.find_map within mapping.components in
      List.find_map (fun (_, (codata : Codata_registry.t)) ->
          List.find_map (fun (observation : Codata_registry.observation) -> Option.bind observation.mapping within)
            codata.observations) (Codata_registry.entries (Theory.syntax theory).codata)
  | _ -> None
