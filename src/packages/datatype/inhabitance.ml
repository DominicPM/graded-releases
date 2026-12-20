[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

let proposition ty = make_exists (make_variable ("x", ty), truth_term)

module Heads = Map.Make (String)

(* The type a term gives once applied to all its arguments. *)
let rec result ty = match as_function_type ty with Some (_, range) -> result range | None -> ty

(* Candidates by the type constructor heading their results, each with its
   place in the order given; those whose result is a type variable, which
   may become any type, are kept apart. *)
type index = { headed : (int * term) list Heads.t; open_results : (int * term) list }

let index candidates =
  let headed, open_results = List.fold_left (fun (headed, open_results) ((_, term) as entry) ->
      match result (type_of term) with
      | Type_application (constructor, _, _) ->
          Heads.update constructor.name (fun found -> Some (entry :: Option.value found ~default:[])) headed, open_results
      | Type_variable _ -> headed, entry :: open_results) (Heads.empty, []) (List.mapi (fun place term -> place, term) candidates) in
  {headed = Heads.map List.rev headed; open_results = List.rev open_results}

(* The candidates whose result may be a value of [target], in the order
   given: no other could give one. *)
let applicable index target =
  let headed = match target with
    | Type_application (constructor, _, _) -> Option.value (Heads.find_opt constructor.name index.headed) ~default:[]
    | Type_variable _ -> [] in
  let rec merge left right = match left, right with
    | [], rest | rest, [] -> List.map snd rest
    | (place, term) :: left', (place', term') :: right' ->
        if place < place' then term :: merge left' right else term' :: merge left right' in
  merge headed index.open_results

(* A value of [target] whose free variables are among [variables], built
   from the candidates of [values] and, when applications are needed, the
   functions of [functions], or [Not_found]. *)
let search syntax ~values ~functions variables ty =
  (* Functions such as an unwrapper can grow the next type indefinitely.
     Try shallow applications first and bound their search separately from
     the existing constructor search. No failed search supplies a theorem. *)
  let applications_left = ref 4096 in
  let rec witness visiting depth available target =
    Work_budget.step ();
    match List.find_opt (fun v -> type_equal (type_of v) target) available with
    | Some variable -> variable
    | None when type_equal target nat_type -> zero_term
    | None when type_equal target prop_type -> truth_term
    | None ->
        if List.exists (type_equal target) visiting then raise Not_found;
        let visiting = target :: visiting in
        (match as_function_type target with
         | Some (domain, range) ->
             let variable = variant available (make_variable ("argument", domain)) in
             make_abstraction (variable, witness visiting depth (variable :: available) range)
         | None ->
             let rec try_candidates ~polymorphic ~application depth = function
               | [] -> raise Not_found
               | _ when application && !applications_left = 0 -> raise Not_found
               | term :: rest ->
                   Work_budget.step ();
                   let attempt () =
                     let term =
                       if polymorphic then instantiate (type_match (result (type_of term)) target []) term
                       else if type_equal (result (type_of term)) target then term
                       else raise Not_found in
                     if application then decr applications_left;
                     let rec apply term =
                       if type_equal (type_of term) target then term
                       else
                         let domain, _ = destruct_function_type (type_of term) in
                         if not (List.for_all (fun tv -> List.exists (type_equal tv) (type_variables target)) (type_variables domain))
                         then raise Not_found;
                         apply (make_application (term, witness visiting depth available domain)) in
                     apply term in
                   match attempt () with
                   | value -> value
                   | exception (Not_found | Failure _ | Kernel.Refused _ | Refusal.Refused _) ->
                       try_candidates ~polymorphic ~application depth rest in
             match try_candidates ~polymorphic:true ~application:false depth (applicable values target) with
             | value -> value
             | exception Not_found ->
                 let scope = List.map destruct_variable available in
                 match Dictionary.class_of syntax target with
                 | Some _ ->
                     (match Dictionary.resolve syntax ~scope target with
                      | Ok dictionary -> dictionary
                      | Error _ -> raise Not_found)
                 | None ->
                     match Dictionary.element syntax ~scope target with
                     | Some value -> value
                     | None when depth = 0 -> raise Not_found
                     | None ->
                         match try_candidates ~polymorphic:false ~application:true (depth - 1)
                                 (List.filter (fun term -> Option.is_some (as_function_type (type_of term))) available) with
                         | value -> value
                         | exception Not_found ->
                             try_candidates ~polymorphic:true ~application:true (depth - 1) (applicable functions target)) in
  let rec deepen = function
    | [] -> raise Not_found
    | depth :: rest ->
        match witness [] depth variables ty with
        | value -> value
        | exception Not_found -> deepen rest in
  deepen [0; 1; 2; 4; 8; 16; 32]

(* A value of [ty] whose free variables are among [variables], or
   [Not_found]. The type's own [constructors] are tried first by
   themselves, before every registered constructor and defined constant
   of the signature is gathered. Their value is kept only if it is closed:
   each variable free in a value is a premise of the inhabitance it gives,
   and the whole search may find a value that needs fewer. *)
let find constructors syntax variables ty =
  let everything () =
    let constructors = constructors @
      List.concat_map (fun (_, (datatype : Datatype_registry.t)) ->
          List.map (fun (constructor : Datatype_registry.constructor) -> constructor.constant)
            datatype.constructors) (Datatype_registry.datatypes syntax.Syntax_context.datatypes) in
    let defined = List.map (fun (name, _) -> make_constant syntax.signature (name, []))
        (definitions syntax.signature) in
    let functions, closed = List.partition (fun term -> Option.is_some (as_function_type (type_of term))) defined in
    search syntax ~values:(index (constructors @ closed)) ~functions:(index functions) variables ty in
  if constructors = [] then everything ()
  else
    match search syntax ~values:(index constructors) ~functions:(index []) variables ty with
    | value when List.is_empty (free_variables value) -> value
    | _ | exception Not_found -> everything ()

(* [⊢ (∃x. ⊤) ⇒ … ⇒ ∃x : ty. ⊤] from a value of [ty], with a premise for
   each of [variables] free in it. *)
let certify variables value ty =
  let variables = List.filter (fun variable -> term_member variable (free_variables value)) variables in
  let theorem = exists (proposition ty) value truth in
  let theorem = List.fold_right (fun variable theorem ->
      let premise = proposition (type_of variable) in
      choose variable (assumption premise) theorem) variables theorem in
  List.fold_right (fun variable theorem -> discharge (proposition (type_of variable)) theorem) variables theorem

let inhabitants parameters = List.mapi (fun i ty -> make_variable ("inhabitant" ^ string_of_int i, ty)) parameters

let constructed syntax ~parameters constructor ty =
  let variables = inhabitants parameters in
  (* The constructor's arguments, which build a value of [ty]. *)
  let rec fields built =
    if type_equal built ty then []
    else match as_function_type built with
      | Some (domain, range) -> domain :: fields range
      | None -> Internal_error.violated "inhabitance: a constructor builds a value of the type" in
  (* Each field is searched for on its own, with its own bound, and a field
     the search cannot inhabit is a premise, one for each such type. *)
  let premises, values = List.fold_left_map (fun premises field ->
      match find [] syntax variables field with
      | value -> (premises, value)
      | exception Not_found ->
          match List.find_opt (fun premise -> type_equal (type_of premise) field) premises with
          | Some premise -> (premises, premise)
          | None ->
              let premise = make_variable ("inhabitant" ^ string_of_int (List.length variables + List.length premises), field) in
              (premises @ [ premise ], premise))
      [] (fields (type_of constructor)) in
  certify (variables @ premises) (make_applications (constructor, values)) ty

(* Whether [ty] mentions the type constructor of one of [sorts]. *)
let mentions sorts ty =
  let heads = List.filter_map (fun sort -> match sort with
      | Type_application (constructor, _, _) -> Some constructor
      | Type_variable _ -> None) sorts in
  let rec mentions ty = match ty with
    | Type_variable _ -> false
    | Type_application (constructor, arguments, _) ->
        List.exists (symbol_equal constructor) heads || List.exists mentions arguments in
  mentions ty

let chosen ~sorts constructors =
  List.find_map (fun (constructor : Datatype_registry.constructor) ->
      if List.for_all (function
          | Datatype_registry.Field field -> not (mentions sorts field)
          | Rec | Nested _ -> false) constructor.arguments
      then Some constructor.constant
      else None) constructors

(* The chosen constructor of the registered datatype heading [ty], at [ty]. *)
let registered syntax ty =
  Option.bind (Datatype_registry.declared_at syntax.Syntax_context.datatypes ty) (fun (datatype : Datatype_registry.t) ->
      let sorts = match datatype.group with Some group -> group.sorts | None -> [ datatype.ty ] in
      Option.map (instantiate (type_match datatype.ty ty [])) (chosen ~sorts datatype.constructors))

let prove ?(constructors = []) ?chosen syntax ~parameters ty =
  let variables = inhabitants parameters in
  match find constructors syntax variables ty with
  | value -> certify variables value ty
  | exception Not_found ->
      match (match chosen with Some _ -> chosen | None -> registered syntax ty) with
      | Some constructor -> constructed syntax ~parameters constructor ty
      | None ->
          Refusal.refuse ("inhabitance: found no value of the declared type: the bounded search builds one from constructors, "
                          ^ "defined constants, class instances and inhabitants of the type parameters, and assumes no "
                          ^ "concrete type inhabited; a datatype with a constructor none of whose arguments holds a value "
                          ^ "of its type is instead inhabited on condition that the first such constructor's fields are, "
                          ^ "and a comprehension type may be empty")
