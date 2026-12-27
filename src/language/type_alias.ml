[@@@warning "+4"]

module Names = Shared_map.Make (String)

type entry = {
  name : Ident.t;
  parameters : string list;
  body : Kernel.simple_type;
  range : Source.range;
}
type t = entry Names.t
let empty = Names.empty
let find = Names.find_opt
let mem = Names.mem
let bindings = Names.bindings

let validate signature entry =
  if List.length (List.sort_uniq String.compare entry.parameters) <> List.length entry.parameters then
    Refusal.refuse "a type alias has duplicate parameters";
  List.iter (fun ty ->
      let name = Syntax.destruct_type_variable ty in
      if not (List.mem name entry.parameters) then
        Refusal.refuse ("undeclared type variable " ^ name ^ " in type alias " ^ Ident.to_string entry.name))
    (Kernel.type_variables entry.body);
  if not (Kernel.Signature.admits_type signature entry.body) then
    Refusal.refuse "type alias belongs to another signature";
  if Option.is_some (Kernel.type_arity_opt signature (Ident.to_string entry.name)) then
    Refusal.refuse ("type " ^ Ident.to_string entry.name ^ " is already declared")

let instantiate entry arguments =
  if List.length arguments <> List.length entry.parameters then
    Refusal.refuse (Printf.sprintf "type alias %s expects %d arguments, got %d"
                      (Ident.to_string entry.name) (List.length entry.parameters) (List.length arguments));
  Kernel.substitute_types (List.map2 (fun argument parameter -> argument, Kernel.to_type_variable (Kernel.make_type_variable parameter))
                       arguments entry.parameters) entry.body

let equivalent left right =
  List.length left.parameters = List.length right.parameters &&
  let arguments = List.mapi (fun index _ -> Kernel.make_type_variable ("__alias_parameter_" ^ string_of_int index)) left.parameters in
  Kernel.type_equal (instantiate left arguments) (instantiate right arguments)

let agree refuse name left right = if left == right || equivalent left right then left else refuse name

let add signature entry table =
  validate signature entry;
  let name = Ident.to_string entry.name in
  let refuse name = Refusal.refuse ("conflicting type alias " ^ name) in
  Names.update name (function None -> Some entry | Some old -> Some (agree refuse name old entry)) table
let merge tables =
  List.fold_left (Names.union (fun name a b -> Some (agree (Context_merge.refuse "type alias") name a b))) empty tables
let map_origins relocate = Names.map (fun entry -> {entry with range = relocate entry.range})

let visible scope entry =
  match List.rev (Ident.components entry.name) with
  | [] | [_] -> true
  | _ :: parents -> Namespace.visible scope (Ident.make (List.rev parents))

let template entry =
  let rec convert ty =
    Work_budget.step ();
    match ty with
    | Kernel.Type_variable parameter -> Mixfix.Type_parameter parameter
    | Type_application (constructor, arguments, _) -> Mixfix.Type_constructor (constructor.name, List.map convert arguments) in
  convert entry.body

let specificity entry = Mixfix.type_specificity (template entry)

let proximity scope entry =
  let current = Ident.components (Namespace.qualify scope (Ident.of_string "x")) in
  let parents = List.rev (List.tl (List.rev (Ident.components entry.name))) in
  let rec prefix left right = match left, right with
    | [], _ -> true | a :: rest, b :: tail when a = b -> prefix rest tail | _ -> false in
  if prefix parents current then -(List.length parents) else 1

let printable scope table =
  Names.bindings table |> List.filter_map (fun (_, entry) ->
      if visible scope entry && Syntax.is_type_application entry.body &&
         List.for_all (fun parameter -> List.exists (fun ty -> Syntax.destruct_type_variable ty = parameter)
                         (Kernel.type_variables entry.body)) entry.parameters
      then Some entry else None)
  |> List.sort (fun a b -> compare (proximity scope a, -(specificity a), Ident.to_string a.name)
                                   (proximity scope b, -(specificity b), Ident.to_string b.name))

let match_arguments ~split ~equal entry ty =
  let rec match_ bindings template ty =
    Work_budget.step ();
    match template with
    | Kernel.Type_variable parameter ->
        (match List.assoc_opt parameter bindings with
         | None -> Some ((parameter, ty) :: bindings)
         | Some previous when equal previous ty -> Some bindings
         | Some _ -> None)
    | Type_application (constructor, arguments, _) ->
        match split ty with
        | Some (name, types) when name = constructor.name && List.length arguments = List.length types ->
            List.fold_left2 (fun bindings template ty ->
                Option.bind bindings (fun bindings -> match_ bindings template ty)) (Some bindings) arguments types
        | _ -> None in
  Option.bind (match_ [] entry.body ty) (fun bindings ->
      if List.for_all (fun name -> List.mem_assoc name bindings) entry.parameters
      then Some (List.map (fun name -> List.assoc name bindings) entry.parameters) else None)
