[@@@warning "+4"]

open Kernel
open Syntax

type kind = Equal_by | Compare_by | Total

let kind_name = function Equal_by -> "equal_by" | Compare_by -> "compare_by" | Total -> "total"

type operation = { constant : term; laws : thm list }

let rec codomain count ty =
  if count = 0 then Some ty
  else Option.bind (as_function_type ty) (fun (_, range) -> codomain (count - 1) range)

let with_constant operation constant = {operation with constant}

let restore_operation ~constant ~laws = {constant; laws}

let result_type kind term =
  let ty = type_of term in
  match kind with
  | Equal_by -> codomain 3 ty
  | Compare_by -> codomain 4 ty
  | Total -> codomain 1 ty

(* The type of an optional operation whose results have type [result]. *)
let expected kind ~value_type ~parameter ~target_parameter ~result =
  let target = substitute_types [target_parameter,to_type_variable parameter] value_type in
  let arrows domains codomain = List.fold_right (fun domain ty -> make_function_type (domain,ty)) domains codomain in
  match kind with
  | Equal_by -> arrows [arrows [parameter;target_parameter] result;value_type;target] result
  | Compare_by -> arrows [arrows [parameter;target_parameter;result] result;value_type;target;result] result
  | Total -> make_function_type (substitute_types [result,to_type_variable parameter] value_type,result)

(* The canonical names of the constants a term mentions. *)
let rec constants term acc =
  if is_constant term then fst (destruct_constant term) :: acc
  else if is_application term then
    let operator,operand = destruct_application term in
    constants operator (constants operand acc)
  else if is_abstraction term then constants (snd (destruct_abstraction term)) acc
  else acc

let mentions constant fact = List.mem (fst (destruct_constant constant)) (constants (conclusion fact) [])

(* The operation's type, checked: [None] when it is not of the kind's form
   at the interface, with results of a type that mentions neither live
   parameter. *)
let checked kind ~value_type ~parameter ~target_parameter term =
  match result_type kind term with
  | None -> None
  | Some result ->
      let live = [parameter;target_parameter] in
      if List.exists (fun variable -> type_member variable live) (type_variables result) then None
      else
        let expected = expected kind ~value_type ~parameter ~target_parameter ~result in
        match type_match_opt (type_of term) expected [] with
        | None -> None
        | Some substitution -> Some (instantiate substitution term)

let operation kind ~value_type ~parameter ~target_parameter ~facts term =
  if not (is_constant term) then Refusal.refuse ("container: " ^ kind_name kind ^ " must be a constant");
  match checked kind ~value_type ~parameter ~target_parameter term with
  | None ->
      Refusal.refuse ("container: " ^ kind_name kind ^ " does not have the type its operation has at the named datatype")
  | Some constant ->
      {constant;laws = List.filter (mentions constant) facts}

type entry = {
  value_type : simple_type;
  parameter : simple_type;
  target_parameter : simple_type;
  mapping : term;
  map_equations : thm list;
  lifting : term;
  related_equations : thm list;
  member : term;
  member_equations : thm list;
  every : term;
  every_equations : thm list;
  monotone : thm list;
  invariance : thm option;
  equal_by : operation option;
  compare_by : operation option;
  total : operation option;
}

let key value_type parameter =
  let name,arguments = destruct_type value_type in
  let positions = List.filter_map (fun (i,argument) -> if type_equal argument parameter then Some i else None)
      (List.mapi (fun i argument -> i,argument) arguments) in
  if positions = [] then invalid_arg "container interface: the live parameter must be a direct datatype argument";
  name ^ "/" ^ String.concat "," (List.map string_of_int positions)

let make ?invariance ?equal_by ?compare_by ?total signature ~value_type ~parameter ~target_parameter ~mapping ~map_equations
    ~lifting ~related_equations ~member ~member_equations ~every ~every_equations ~monotone =
  if not (is_type_variable parameter && is_type_variable target_parameter)
      || type_member target_parameter (type_variables value_type) then
    invalid_arg "container interface: source and target live parameters must be independent type variables";
  ignore (key value_type parameter);
  let target = substitute_types [target_parameter,to_type_variable parameter] value_type in
  let relation = make_function_type (parameter,make_function_type (parameter,prop_type)) in
  let expected_map = make_function_type (make_function_type (parameter,target_parameter),make_function_type (value_type,target)) in
  let expected_lift = make_function_type (relation,make_function_type (value_type,make_function_type (value_type,prop_type))) in
  let expected_member = make_function_type (parameter,make_function_type (value_type,prop_type)) in
  let expected_every = make_function_type (make_function_type (parameter,prop_type),make_function_type (value_type,prop_type)) in
  List.iter (fun (operation,expected) ->
    if not (Signature.admits_term signature operation && free_variables operation = [] && type_equal (type_of operation) expected) then
      invalid_arg "container interface: an operation has a foreign signature or the wrong datatype instance")
    [mapping,expected_map;lifting,expected_lift;member,expected_member;every,expected_every];
  List.iter (fun theorem ->
    if context theorem <> [] || hypotheses theorem <> [] || not (Signature.admits signature theorem) then
      invalid_arg "container interface: equation hints must be closed checked facts in this signature")
    (map_equations @ related_equations @ member_equations @ every_equations @ monotone @ Option.to_list invariance);
  List.iter (fun (kind,operation) -> match operation with
    | None -> ()
    | Some operation ->
        let typed = match checked kind ~value_type ~parameter ~target_parameter operation.constant with
          | Some instance -> term_equal instance operation.constant
          | None -> false in
        if not (typed && Signature.admits_term signature operation.constant) then
          invalid_arg ("container interface: " ^ kind_name kind ^ " has a foreign signature or the wrong type");
        if List.exists (fun law -> context law <> [] || hypotheses law <> [] || not (Signature.admits signature law))
            operation.laws then
          invalid_arg ("container interface: the laws of " ^ kind_name kind ^ " must be closed checked facts in this signature"))
    [Equal_by,equal_by;Compare_by,compare_by;Total,total];
  {value_type;parameter;target_parameter;mapping;map_equations;lifting;related_equations;
   member;member_equations;every;every_equations;monotone;invariance;equal_by;compare_by;total}

let optional entry = function
  | Equal_by -> entry.equal_by
  | Compare_by -> entry.compare_by
  | Total -> entry.total

let instance entry kind ~value_type ~target_parameter =
  Option.map (fun operation ->
      let own = type_variables entry.value_type @ [entry.target_parameter] in
      let auxiliaries = List.filter (fun variable -> not (type_member variable own))
          (term_type_variables operation.constant) in
      let renaming = rename_type_variables_apart ~avoid:(own @ type_variables value_type @ [target_parameter])
          auxiliaries in
      let source = type_match entry.value_type value_type [] in
      let constant = instantiate [target_parameter,to_type_variable entry.target_parameter]
          (instantiate source (instantiate renaming operation.constant)) in
      {operation with constant}) (optional entry kind)

let validate signature entry =
  ignore (make ?invariance:entry.invariance ?equal_by:entry.equal_by ?compare_by:entry.compare_by ?total:entry.total signature ~value_type:entry.value_type ~parameter:entry.parameter ~target_parameter:entry.target_parameter
    ~mapping:entry.mapping ~map_equations:entry.map_equations ~lifting:entry.lifting ~related_equations:entry.related_equations
    ~member:entry.member ~member_equations:entry.member_equations ~every:entry.every ~every_equations:entry.every_equations
    ~monotone:entry.monotone)

module Names = Map.Make (String)
type state = entry Names.t
let empty = Names.empty
let entries state = List.map snd (Names.bindings state)
let entry_key entry = key entry.value_type entry.parameter

let same left right =
  type_equal left.value_type right.value_type && type_equal left.parameter right.parameter
  && type_equal left.target_parameter right.target_parameter && term_equal left.mapping right.mapping
  && term_equal left.lifting right.lifting && term_equal left.member right.member && term_equal left.every right.every
  && List.for_all2 (List.equal (fun a b -> Syntax.compare_thm a b = 0))
    [left.map_equations;left.related_equations;left.member_equations;left.every_equations;left.monotone]
    [right.map_equations;right.related_equations;right.member_equations;right.every_equations;right.monotone]
  && Option.equal (fun a b -> Syntax.compare_thm a b = 0) left.invariance right.invariance
  && List.for_all (fun kind ->
       Option.equal (fun a b -> term_equal a.constant b.constant
                                && List.equal (fun a b -> Syntax.compare_thm a b = 0) a.laws b.laws)
         (optional left kind) (optional right kind)) [Equal_by;Compare_by;Total]

let register state entry =
  let key = entry_key entry in
  match Names.find_opt key state with
  | None -> Names.add key entry state
  | Some other when same other entry -> state
  | Some _ -> Refusal.refuse ("conflicting container interfaces for " ^ key)

let find state ~value_type ~parameter =
  let key = key value_type parameter in
  match Names.find_opt key state with
  | None -> None
  | Some entry ->
      (match type_match_opt entry.value_type value_type [] with
       | Some substitution when type_equal (substitute_types substitution entry.parameter) parameter -> Some entry
       | Some _ | None -> None)

let merge states =
  let all = Context_merge.named ~kind:"container interface" ~key:entry_key ~equal:same (List.map entries states) in
  List.fold_left register empty all

let difference left right = if left == right then Names.empty else Names.filter (fun key _ -> not (Names.mem key right)) left
let same_entries left right =
  List.equal (fun (key, a) (key', b) -> String.equal key key' && same a b) (Names.bindings left) (Names.bindings right)
