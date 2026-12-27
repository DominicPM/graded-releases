[@@@warning "+4"]

open Kernel
open Syntax

type role = Native_recursion_spec.role =
  | Return | Recur | Calls | Results_nil | Results_cons | Settle | Branch | Bind
type law = {role : role; fact : Ident.t; theorem : thm; origin : Source.range option}
type entry = {name : Ident.t; computation : string; return_ : string; recur : string; calls : string;
              bind : string option; list : string; nil : string; cons : string; relation : string; laws : law list;
              origin : Source.range option}
type branching = {name : Ident.t; computation : string; settle : string; branch : string; relation : string;
                  laws : law list; origin : Source.range option}
let refuse message = Refusal.refuse ("native mapping: " ^ message)
let role_keyword = Native_recursion_spec.role_keyword
let roles bind = [Return; Recur; Calls; Results_nil; Results_cons]
  @ (match bind with None -> [] | Some _ -> [Bind])
let branching_roles = [Settle; Branch]

let rec mentions name = function
  | Constant (symbol, _) -> String.equal symbol.name name
  | Variable _ -> false
  | Application (left, right, _) -> mentions name left || mentions name right
  | Abstraction (left_binder, right, _) -> let left = var_term left_binder in mentions name left || mentions name right

(* The constants' types at two distinct type variables: each declared scheme
   must be exactly the expected one up to a renaming of its variables. *)
let expected_types signature (entry : entry) =
  let alpha = alpha_type and beta = beta_type in
  let ( --> ) argument result = make_function_type (argument, result) in
  if type_arity_opt signature entry.computation <> Some 2 then
    refuse "the recursion model's computation type takes two parameters";
  let computation = make_type signature (entry.computation, [alpha; beta]) in
  if type_arity_opt signature entry.list <> Some 1 then refuse "the recursion model's list type takes one parameter";
  let list argument = make_type signature (entry.list, [argument]) in
  [entry.return_, beta --> computation;
   entry.recur, alpha --> ((beta --> beta) --> computation);
   entry.calls, alpha --> (list alpha --> ((beta --> (list beta --> beta)) --> computation));
   entry.nil, list alpha;
   entry.cons, alpha --> (list alpha --> list alpha);
   entry.relation, (alpha --> computation) --> (computation --> (beta --> prop_type))]
  @ (match entry.bind with None -> [] | Some bind ->
       [bind, alpha --> ((beta --> computation) --> computation)])
let check_scheme signature (name, expected) =
  let declared = match constant_type_opt signature name with
    | Some declared -> declared
    | None -> refuse ("unknown recursion model constant " ^ name) in
  let renaming = match type_match_opt declared expected [] with Some matched -> matched | None -> [] in
  let images = List.map fst renaming in
  if not (type_equal (substitute_types renaming declared) expected && List.for_all is_type_variable images
          && List.length (List.sort_uniq compare (List.map destruct_type_variable images)) = List.length images) then
    refuse ("the recursion model constant " ^ name ^ " does not have its required type")

(* Every law is a closed theorem of the signature within the bound that
   mentions what its role describes, and every constant's support lies
   within the bound. *)
let check_laws ?bound control signature ~subjects ~constants laws =
  List.iter (fun law ->
      Search_control.step control;
      let statement = conclusion law.theorem in
      if not (Signature.admits signature law.theorem && hypotheses law.theorem = [] && context law.theorem = []
              && free_variables statement = []) then
        refuse ("the " ^ role_keyword law.role ^ " law " ^ Ident.to_string law.fact ^ " is not a closed theorem of the current signature");
      List.iter (fun subject -> if not (mentions subject statement) then
          refuse ("the " ^ role_keyword law.role ^ " law " ^ Ident.to_string law.fact ^ " does not mention " ^ subject))
        (subjects law.role);
      Option.iter (fun bound -> if not (World.leq (grade law.theorem) bound) then
          refuse ("the " ^ role_keyword law.role ^ " law exceeds the selected world")) bound) laws;
  Option.iter (fun bound -> List.iter (fun name ->
      if not (World.leq (constant_support signature name) bound) then
        refuse ("the recursion model constant " ^ name ^ " exceeds the selected world")) constants) bound

let check ?bound control signature (entry : entry) =
  let expected = expected_types signature entry in
  List.iter (fun expected -> Search_control.step control; check_scheme signature expected) expected;
  if not (List.equal (=) (List.map (fun law -> law.role) entry.laws) (roles entry.bind)) then
    refuse "a recursion model has return, recur, calls and two results laws, followed by its bind law when it has a Bind constructor";
  (* A law is about evaluation at its own constructor; a results law is
     about the ordered results at its own list constructor. *)
  let subjects = function
    | Return -> [entry.relation; entry.return_] | Recur -> [entry.relation; entry.recur]
    | Calls -> [entry.relation; entry.calls] | Results_nil -> [entry.nil] | Results_cons -> [entry.cons]
    | Bind -> [entry.relation; Internal_error.expected "the bind operation" entry.bind]
    | Settle | Branch -> [] in
  check_laws ?bound control signature ~subjects ~constants:(List.map fst expected) entry.laws

(* The branching constants' types at three distinct type variables: the
   inputs of the calls, their results and the branch indices. *)
let branching_types signature (entry : branching) =
  let alpha = alpha_type and beta = beta_type and rho = make_type_variable "ρ" in
  let ( --> ) argument result = make_function_type (argument, result) in
  if type_arity_opt signature entry.computation <> Some 3 then
    refuse "the branching model's computation type takes three parameters";
  let computation = make_type signature (entry.computation, [alpha; beta; rho]) in
  [entry.settle, beta --> computation;
   entry.branch, (rho --> alpha) --> (((rho --> beta) --> beta) --> computation);
   entry.relation, (alpha --> computation) --> (computation --> (beta --> prop_type))]

let check_branching ?bound control signature (entry : branching) =
  let expected = branching_types signature entry in
  List.iter (fun expected -> Search_control.step control; check_scheme signature expected) expected;
  if not (List.equal (=) (List.map (fun law -> law.role) entry.laws) branching_roles) then
    refuse "a branching model has one law for each of settle and branch";
  let subjects = function
    | Settle -> [entry.relation; entry.settle] | Branch -> [entry.relation; entry.branch]
    | Return | Recur | Calls | Results_nil | Results_cons | Bind -> [] in
  check_laws ?bound control signature ~subjects ~constants:(List.map fst expected) entry.laws

let make ?control ?bind signature ~name ~computation ~constructors:(return_, recur, calls) ~list
    ~list_constructors:(nil, cons) ~relation ~laws ~origin =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let laws = List.map (fun (role, fact, theorem, origin) -> {role; fact; theorem; origin}) laws in
  let entry = {name; computation; return_; recur; calls; bind; list; nil; cons; relation; laws; origin} in
  check control signature entry;
  entry
let validate ?control signature entry =
  let control = Search_control.resolve control in
  Search_control.observe control (fun () -> check control signature entry)
let admit ?control ~bound signature entry =
  let control = Search_control.resolve control in
  Search_control.observe control (fun () -> check ~bound control signature entry)
let find (entry : entry) role = match List.find_opt (fun law -> law.role = role) entry.laws with
  | Some law -> law
  | None -> invalid_arg ("Native_recursion_package.find: the entry has no " ^ role_keyword role ^ " law")
let map_origins control relocate (entry : entry) =
  Search_control.step control;
  {entry with origin = Option.map relocate entry.origin;
              laws = List.map (fun (law : law) -> {law with origin = Option.map relocate law.origin}) entry.laws}
(* The constants are checked by name against the signature, so the generic
   description carries only the law evidence. *)
let describe (entry : entry) =
  {Target_mapping_package.name = entry.name; origin = entry.origin; types = []; terms = [];
   evidence = List.map (fun law ->
       {Target_mapping_package.label = role_keyword law.role ^ " law"; theorem = law.theorem; origin = law.origin}) entry.laws}
let same control (left : entry) (right : entry) =
  Search_control.step control;
  List.equal String.equal
    [left.computation; left.return_; left.recur; left.calls; left.list; left.nil; left.cons; left.relation]
    [right.computation; right.return_; right.recur; right.calls; right.list; right.nil; right.cons; right.relation]
  && Option.equal String.equal left.bind right.bind
  && List.equal (fun a b -> a.role = b.role && Ident.to_string a.fact = Ident.to_string b.fact) left.laws right.laws
let provider = Target_mapping_package.provider ~name:"checked-recursion-model" ~describe
    ~validate:(fun (context : Target_mapping_package.context) entry ->
        match context.bound with
        | None -> check context.control context.signature entry
        | Some bound -> check ~bound context.control context.signature entry)
    ~same ~map_origins
let pack = Target_mapping_package.pack provider
let project = Target_mapping_package.project provider

let make_branching ?control signature ~name ~computation ~constructors:(settle, branch) ~relation ~laws ~origin =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let laws = List.map (fun (role, fact, theorem, origin) -> {role; fact; theorem; origin}) laws in
  let entry = {name; computation; settle; branch; relation; laws; origin} in
  check_branching control signature entry;
  entry
let validate_branching ?control signature entry =
  let control = Search_control.resolve control in
  Search_control.observe control (fun () -> check_branching control signature entry)
let admit_branching ?control ~bound signature entry =
  let control = Search_control.resolve control in
  Search_control.observe control (fun () -> check_branching ~bound control signature entry)
let find_branching (entry : branching) role = match List.find_opt (fun law -> law.role = role) entry.laws with
  | Some law -> law
  | None -> invalid_arg ("Native_recursion_package.find_branching: the model has no " ^ role_keyword role ^ " law")
let branching_provider = Target_mapping_package.provider ~name:"checked-branching-model"
    ~describe:(fun (entry : branching) ->
        {Target_mapping_package.name = entry.name; origin = entry.origin; types = []; terms = [];
         evidence = List.map (fun law ->
             {Target_mapping_package.label = role_keyword law.role ^ " law"; theorem = law.theorem; origin = law.origin})
             entry.laws})
    ~validate:(fun (context : Target_mapping_package.context) entry ->
        match context.bound with
        | None -> check_branching context.control context.signature entry
        | Some bound -> check_branching ~bound context.control context.signature entry)
    ~same:(fun control (left : branching) (right : branching) ->
        Search_control.step control;
        List.equal String.equal [left.computation; left.settle; left.branch; left.relation]
          [right.computation; right.settle; right.branch; right.relation]
        && List.equal (fun a b -> a.role = b.role && Ident.to_string a.fact = Ident.to_string b.fact) left.laws right.laws)
    ~map_origins:(fun control relocate (entry : branching) ->
        Search_control.step control;
        {entry with origin = Option.map relocate entry.origin;
                    laws = List.map (fun (law : law) -> {law with origin = Option.map relocate law.origin}) entry.laws})
let pack_branching = Target_mapping_package.pack branching_provider
let project_branching = Target_mapping_package.project branching_provider
