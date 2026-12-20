[@@@warning "+4"]

open Kernel
open Syntax

type role = Native_array_spec.role = Index | Length | Update | Push | Make | Fold
type law = {role : role; fact : Ident.t; theorem : thm; definition : thm; origin : Source.range option}
type target = Native_datatype_package.target = {backend : string; origin : Source.range option}
type entry = {name : Ident.t; source_type : simple_type; wrap : term; evidence : thm; nil : term; cons : term;
              none : term option; some : term option; laws : law list; targets : target list;
              origin : Source.range option}
let refuse message = Refusal.refuse ("native mapping: " ^ message)
let role_keyword = Native_array_spec.role_keyword
let roles = Native_array_spec.roles
let rank role =
  let rec index position = function
    | [] -> assert false
    | candidate :: rest -> if candidate = role then position else index (position + 1) rest in
  index 0 roles

let variable name ty = make_variable (name, ty)
let apply = make_applications
let forall variables body = List.fold_right (fun variable body -> make_forall (variable, body)) variables body
let arrow arguments result = List.fold_right (fun argument result -> make_function_type (argument, result)) arguments result
let rec conjoin = function
  | [] -> truth_term
  | [last] -> last
  | first :: rest -> make_conjunction (first, conjoin rest)

(* Only a function type has a result to descend into. *)
let[@warning "-4"] rec fields_of ty = match ty with
  | Type_application (symbol, [argument; result], _) when symbol_equal symbol function_symbol -> argument :: fields_of result
  | _ -> []
(* Only a function type has a result to descend into. *)
let[@warning "-4"] rec result_of ty = match ty with
  | Type_application (symbol, [_; rest], _) when symbol_equal symbol function_symbol -> result_of rest
  | _ -> ty

(* The body of a role's law, as an abstraction over the wrapping constructor
   and the operation: a list function [g], fixed by the constructor-anchored
   equations of the role, with which the operation agrees on every wrapped
   list. The equations determine [g] by structural recursion, and every value
   is a wrapped list, so the law determines the operation. *)
let body ~nil ~cons ~none ~some wrap operation role =
  let list = fst (destruct_function_type (type_of wrap)) in
  let element = match fields_of (type_of cons) with element :: _ -> element | [] -> refuse "the list cons has no element" in
  let h = variable "h" element and t = variable "t" list and xs = variable "xs" list
  and y = variable "y" element and n = variable "n" nat_type in
  let cons_ h t = apply (cons, [h; t]) and wrapped xs = make_application (wrap, xs) in
  let result = result_of (type_of operation) in
  let g, equations, agreement = match role with
    | Index ->
        let none = Internal_error.expected "the some constructor" none and some = Internal_error.expected "the some constructor" some in
        let g = variable "g" (arrow [list; nat_type] result) in
        g, [forall [n] (make_equation (apply (g, [nil; n]), none));
            forall [h; t] (make_equation (apply (g, [cons_ h t; zero_term]), make_application (some, h)));
            forall [h; t; n] (make_equation (apply (g, [cons_ h t; make_successor n]), apply (g, [t; n])))],
        forall [xs; n] (make_equation (apply (operation, [wrapped xs; n]), apply (g, [xs; n])))
    | Length ->
        let g = variable "g" (arrow [list] nat_type) in
        g, [make_equation (make_application (g, nil), zero_term);
            forall [h; t] (make_equation (make_application (g, cons_ h t), make_successor (make_application (g, t))))],
        forall [xs] (make_equation (make_application (operation, wrapped xs), make_application (g, xs)))
    | Update ->
        let g = variable "g" (arrow [list; nat_type; element] list) in
        g, [forall [n; y] (make_equation (apply (g, [nil; n; y]), nil));
            forall [h; t; y] (make_equation (apply (g, [cons_ h t; zero_term; y]), cons_ y t));
            forall [h; t; n; y] (make_equation (apply (g, [cons_ h t; make_successor n; y]),
                cons_ h (apply (g, [t; n; y]))))],
        forall [xs; n; y] (make_equation (apply (operation, [wrapped xs; n; y]), wrapped (apply (g, [xs; n; y]))))
    | Push ->
        let g = variable "g" (arrow [list; element] list) in
        g, [forall [y] (make_equation (apply (g, [nil; y]), cons_ y nil));
            forall [h; t; y] (make_equation (apply (g, [cons_ h t; y]), cons_ h (apply (g, [t; y]))))],
        forall [xs; y] (make_equation (apply (operation, [wrapped xs; y]), wrapped (apply (g, [xs; y]))))
    | Make ->
        let g = variable "g" (arrow [nat_type; element] list) in
        g, [forall [y] (make_equation (apply (g, [zero_term; y]), nil));
            forall [n; y] (make_equation (apply (g, [make_successor n; y]), cons_ y (apply (g, [n; y]))))],
        forall [n; y] (make_equation (apply (operation, [n; y]), wrapped (apply (g, [n; y]))))
    | Fold ->
        let combine = arrow [result; element] result in
        let f = variable "f" combine and e = variable "e" result in
        let g = variable "g" (arrow [combine; result; list] result) in
        g, [forall [f; e] (make_equation (apply (g, [f; e; nil]), e));
            forall [f; e; h; t] (make_equation (apply (g, [f; e; cons_ h t]),
                apply (g, [f; apply (f, [e; h]); t])))],
        forall [f; e; xs] (make_equation (apply (operation, [f; e; wrapped xs]), apply (g, [f; e; xs]))) in
  make_abstractions ([wrap; operation], make_exists (g, conjoin (equations @ [agreement])))

(* The type the operation of each role has, over the array type [array], its
   element, the option type of an index and the accumulator of a fold. *)
let operation_type ~array ~element ~option ~accumulator = function
  | Index -> arrow [array; nat_type] option
  | Length -> arrow [array] nat_type
  | Update -> arrow [array; nat_type; element] array
  | Push -> arrow [array; element] array
  | Make -> arrow [nat_type; element] array
  | Fold -> arrow [arrow [accumulator; element] accumulator; accumulator; array] accumulator

let closed ?bound control signature theorem =
  Search_control.step control;
  if not (List.is_empty (hypotheses theorem) && List.is_empty (Kernel.context theorem)
          && Signature.admits signature theorem
          && Option.fold ~none:true ~some:(fun bound -> World.leq (grade theorem) bound) bound) then
    refuse "array law evidence must be closed, admitted and available in the requested world"
let defined signature head =
  let name, _ = match as_constant head with Some matched -> matched | None -> refuse "an array law is not headed by a constant" in
  match Kernel.definition signature name with
  | Some theorem -> theorem
  | None -> refuse ("array law " ^ name ^ " has no checked definition")
(* A definition [c = body] at the instance [head] of [c]. *)
let defines definition head body =
  let defined_head, _ = destruct_equation (conclusion definition) in
  let substitution = match type_match_opt (type_of defined_head) (type_of head) [] with Some matched -> matched | None -> [] in
  alpha_equal (conclusion (instantiate_type_variables substitution definition)) (make_equation (head, body))

let law ?control signature ~role ~fact ~theorem ~origin =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  closed control signature theorem;
  let head, _ = strip_applications (conclusion theorem) in
  let definition = defined signature head in
  closed control signature definition;
  {role; fact; theorem; definition; origin}

let operands law = snd (strip_applications (conclusion law.theorem))
let law_head law = fst (strip_applications (conclusion law.theorem))
let operation law = match operands law with
  | [_; operation] -> operation
  | _ -> refuse ("the " ^ role_keyword law.role ^ " law has two operands, the constructor and the operation")

let check ?bound control signature entry =
  Search_control.step control;
  if entry.targets = [] then refuse "a package requires at least one target";
  ignore (List.fold_left (fun seen (target : target) ->
      Search_control.step control;
      if target.backend = "" || String.length target.backend > 200 || List.mem target.backend seen then
        refuse "target backend identifiers must be nonempty and distinct";
      target.backend :: seen) [] entry.targets);
  if not (List.for_all is_constant ([entry.wrap; entry.nil; entry.cons] @ Option.to_list entry.none
                                    @ Option.to_list entry.some)
          && List.for_all (Signature.admits_term signature) [entry.wrap; entry.nil; entry.cons]) then
    refuse "an array presentation names admitted constructors";
  let list = match fields_of (type_of entry.wrap) with
    | [list] when type_equal (result_of (type_of entry.wrap)) entry.source_type -> list
    | _ -> refuse "the array constructor wraps exactly one list as the source type" in
  let element = match fields_of (type_of entry.cons) with
    | [element; tail] when type_equal tail list && type_equal (result_of (type_of entry.cons)) list
                           && type_equal (type_of entry.nil) list -> element
    | _ -> refuse "the wrapped list's constructors are an empty list and a cons of an element and a tail" in
  (* The array type must have the element type. *)
  (match[@warning "-4"] entry.source_type with
   | Type_application (_, [parameter], _) when type_equal parameter element -> ()
   | _ -> refuse "the array type has the list's element type as its one parameter");
  closed ?bound control signature entry.evidence;
  if not (Constructor_coverage.matches ~control entry.source_type [entry.wrap] entry.evidence) then
    refuse "the exhaustion evidence does not state the one array constructor";
  ignore (List.fold_left (fun previous law ->
      if rank law.role <= previous then refuse "array laws are listed once each, in role order";
      rank law.role) (-1) entry.laws);
  List.iter (fun law -> List.iter (closed ?bound control signature) [law.theorem; law.definition]) entry.laws;
  let option = match entry.none, entry.some with
    | Some none, Some some when type_equal (fields_of (type_of some) |> function [x] -> x | _ -> nat_type) element
                                && type_equal (result_of (type_of some)) (type_of none) -> Some (type_of none)
    | None, None -> None
    | _ -> refuse "the index law's option constructors hold one element" in
  List.iter (fun law ->
      match operands law with
      | [wrap; operation] ->
          if not (term_equal wrap entry.wrap) then
            refuse ("the " ^ role_keyword law.role ^ " law is not stated over the array constructor");
          let option = match option with
            | Some option -> option
            | None when law.role = Index -> refuse "the index law needs the option presentation of its result"
            | None -> nat_type in
          let accumulator = result_of (type_of operation) in
          let expected = operation_type ~array:entry.source_type ~element ~option ~accumulator law.role in
          if not (type_equal (type_of operation) expected) then
            refuse ("the " ^ role_keyword law.role ^ " law's operation has a different type");
          let operation = variable (role_keyword law.role) expected
          and wrap = variable "wrap" (type_of entry.wrap) in
          if not (defines law.definition (law_head law)
                    (body ~nil:entry.nil ~cons:entry.cons ~none:entry.none ~some:entry.some wrap operation law.role)) then
            refuse ("the " ^ role_keyword law.role ^ " law does not have its constructor-anchored definition")
      | _ -> refuse ("the " ^ role_keyword law.role ^ " law has two operands, the constructor and the operation"))
    entry.laws

(* A law at the type variables of the presentation's constructor. A law
   whose operation has a type variable of its own, such as a fold's
   accumulator, may name the element otherwise; its closed statement is
   renamed apart and then matched to the constructor. *)
let aligned wrap law = match operands law with
  | [written; _] ->
      let variables = term_type_variables (conclusion law.theorem) in
      let apart = Syntax.rename_type_variables_apart ~avoid:(type_variables (type_of wrap) @ variables) variables in
      (match type_match_opt (type_of (Kernel.instantiate apart written)) (type_of wrap) [] with
       | Some substitution -> {law with theorem = instantiate_type_variables substitution (instantiate_type_variables apart law.theorem)}
       | None -> law)
  | _ -> law

let make ?control signature ~name ~source_type ~wrap ~evidence ~nil ~cons ~none ~some ~laws ~targets ~origin =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let laws = List.map (aligned wrap) laws in
  let entry = {name; source_type; wrap; evidence; nil; cons; none; some; laws; targets; origin} in
  check control signature entry;
  entry
let validate ?control signature entry =
  let control = Search_control.resolve control in
  Search_control.observe control (fun () -> check control signature entry)
let admit ?control ~bound signature entry =
  let control = Search_control.resolve control in
  Search_control.observe control (fun () -> check ~bound control signature entry)
let find entry role = List.find_opt (fun law -> law.role = role) entry.laws
let target entry ~backend = List.find_opt (fun (target : target) -> target.backend = backend) entry.targets
let at entry ty =
  match type_match_opt entry.source_type ty [] with
  | Some substitution when type_equal (substitute_types substitution entry.source_type) ty ->
      let at = Kernel.instantiate substitution in
      Some (at entry.wrap, List.map (fun law -> law.role, at (operation law)) entry.laws)
  | _ -> None
let map_origins control relocate entry =
  Search_control.step control;
  {entry with origin = Option.map relocate entry.origin;
              laws = List.map (fun (law : law) -> {law with origin = Option.map relocate law.origin}) entry.laws;
              targets = List.map (fun (target : target) -> {target with origin = Option.map relocate target.origin}) entry.targets}
let describe entry =
  {Target_mapping_package.name = entry.name; origin = entry.origin; types = [entry.source_type];
   terms = entry.wrap :: List.map law_head entry.laws;
   evidence = {Target_mapping_package.label = "exhaustion"; theorem = entry.evidence; origin = None}
              :: List.concat_map (fun law ->
       let label = role_keyword law.role ^ " law" in
       List.map (fun theorem -> {Target_mapping_package.label; theorem; origin = law.origin})
         [law.theorem; law.definition]) entry.laws}
let same control left right =
  Search_control.step control;
  List.equal (fun a b -> a.role = b.role && Ident.to_string a.fact = Ident.to_string b.fact) left.laws right.laws
  && List.equal (fun (a : target) (b : target) -> a.backend = b.backend) left.targets right.targets
let provider = Target_mapping_package.provider ~name:"checked-array-presentation" ~describe
    ~validate:(fun (context : Target_mapping_package.context) entry ->
        match context.bound with
        | None -> check context.control context.signature entry
        | Some bound -> check ~bound context.control context.signature entry)
    ~same ~map_origins:map_origins
let pack = Target_mapping_package.pack provider
let project = Target_mapping_package.project provider
