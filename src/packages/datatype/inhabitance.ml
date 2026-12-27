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

(* The type constructors and type variables a type is built of. *)
let rec size ty = match ty with
  | Type_variable _ -> 1
  | Type_application (_, arguments, _) -> List.fold_left (fun total argument -> total + size argument) 1 arguments

(* Whether [target] is headed by the type constructor of a type [seen]
   further up the same path, and is larger. Only a constructor recursive at
   larger arguments, as [Cons : α → seq (α × α) → seq α] is, leads there,
   and following it builds ever larger types without end: a value of such
   a type is never the shallowest, and the search does not look for one.
   Along a path the types of each head then shrink or keep their size, and
   with the type variables fixed and no type met twice the path is finite. *)
let grows target seen = match target, seen with
  | Type_application (constructor, _, _), Type_application (constructor', _, _) ->
      symbol_equal constructor constructor' && size seen < size target
  | (Type_variable _ | Type_application _), _ -> false

(* A value of [target] whose free variables are among [variables], built
   from the candidates of [values] and, when applications are needed, the
   functions of [functions], or [Not_found]. A target that is a class is
   given its canonical dictionary. *)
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
        if Option.is_none (as_function_type target) && List.exists (grows target) visiting then raise Not_found;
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
                   | exception (Not_found | Refusal.Refused _) ->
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

(* The arguments of a function or constructor, in order. *)
let rec arguments ty = match as_function_type ty with
  | Some (domain, range) -> domain :: arguments range
  | None -> []

(* The namespace a kernel name is declared in: all before its last dot. *)
let namespace name = match String.rindex_opt name '.' with
  | Some dot -> String.sub name 0 dot
  | None -> ""

(* Whether a constant's name lies in one of [namespaces], or in a namespace
   within one. *)
let within namespaces name =
  List.exists (fun space ->
      if space = "" then not (String.contains name '.') else String.starts_with ~prefix:(space ^ ".") name) namespaces

(* What a value of [ty] may be built from: the declaration's own
   [constructors]; the constructors of each registered datatype heading
   [ty], a type within it or the field of one of those constructors, and
   so on, in the order first met; and the constants defined in the
   namespace of any of those type constructors, in the order of their
   names. Each is something the type or its fields depend on, declared
   where a type they use is, so that the value is the same whatever other
   theories are imported beside them. *)
let dependencies constructors syntax ty =
  let registry = syntax.Syntax_context.datatypes in
  let rec visit heads found = function
    | [] -> List.rev heads, List.rev found
    | Type_variable _ :: rest -> visit heads found rest
    | (Type_application (constructor, parameters, _) as ty) :: rest ->
        let rest = rest @ parameters in
        if List.mem constructor.name heads then visit heads found rest
        else
          let heads = constructor.name :: heads in
          match Datatype_registry.declared_at registry ty with
          | None -> visit heads found rest
          | Some datatype ->
              let own = List.map (fun (constructor : Datatype_registry.constructor) -> constructor.constant)
                  datatype.constructors in
              visit heads (List.rev_append own found) (rest @ List.concat_map (fun term -> arguments (type_of term)) own) in
  let heads, found = visit [] [] (ty :: List.concat_map (fun term -> arguments (type_of term)) constructors) in
  let found = List.filter (fun term -> not (List.exists (term_equal term) constructors)) found in
  let namespaces = List.sort_uniq String.compare (List.map namespace heads) in
  let defined = List.filter_map (fun (name, _) ->
      if within namespaces name then Some (make_constant syntax.signature (name, [])) else None)
      (definitions syntax.signature) in
  constructors @ found, defined

(* A value of [ty] whose free variables are among [variables], built from
   its {!dependencies}, or [Not_found]. Each variable free in it is a
   premise of the inhabitance it gives. The candidates whose support is
   intuitionistic are tried alone first, so that a value of grade [I] is
   found wherever one can be, and the others only when none is. *)
let find constructors syntax variables ty =
  let constructors, defined = dependencies constructors syntax ty in
  let functions, closed = List.partition (fun term -> Option.is_some (as_function_type (type_of term))) defined in
  let attempt keep =
    let keep = List.filter keep in
    search syntax ~values:(index (keep constructors @ keep closed)) ~functions:(index (keep functions)) variables ty in
  let intuitionistic term = World.leq (term_support term) World.intuitionistic in
  match attempt intuitionistic with
  | value -> value
  | exception Not_found when not (List.for_all intuitionistic (constructors @ defined)) -> attempt (fun _ -> true)

(* [⊢ (∃x. ⊤) ⇒ … ⇒ ∃x : ty. ⊤] from a value of [ty], with a premise for
   each of [variables] free in it. *)
let certify variables value ty =
  let variables = List.filter (fun variable -> term_member variable (free_variables value)) variables in
  let theorem = exists (proposition ty) value truth in
  let theorem = List.fold_right (fun variable theorem ->
      let premise = proposition (type_of variable) in
      choose variable (assumption premise) theorem) variables theorem in
  List.fold_right (fun variable theorem -> discharge (proposition (type_of variable)) theorem) variables theorem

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

let inhabitants parameters = List.mapi (fun i ty -> make_variable ("inhabitant" ^ string_of_int i, ty)) parameters

(* A field mentioning one of the sorts the search cannot inhabit. *)
exception Unfilled

(* {!constructed}, where a field mentioning one of [sorts] the search cannot
   inhabit is no premise but raises [Unfilled]. *)
let build ~sorts syntax ~parameters constructor ty =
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
      | exception Not_found when mentions sorts field -> raise Unfilled
      | exception Not_found ->
          match List.find_opt (fun premise -> type_equal (type_of premise) field) premises with
          | Some premise -> (premises, premise)
          | None ->
              let premise = make_variable ("inhabitant" ^ string_of_int (List.length variables + List.length premises), field) in
              (premises @ [ premise ], premise))
      [] (fields (type_of constructor)) in
  certify (variables @ premises) (make_applications (constructor, values)) ty

let constructed syntax ~parameters constructor ty = build ~sorts:[] syntax ~parameters constructor ty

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

let prove ?(constructors = []) ?chosen ?(sorts = []) syntax ~parameters ty =
  let variables = inhabitants parameters in
  match find constructors syntax variables ty with
  | value -> certify variables value ty
  | exception Not_found ->
      match (match chosen with Some _ -> chosen | None -> registered syntax ty) with
      | Some constructor -> constructed syntax ~parameters constructor ty
      | None ->
          (* A constructor whose arguments of the group the search fills,
             as an empty container does a nested one, gives the type on
             condition of its other fields alone. *)
          let built constructor = match build ~sorts syntax ~parameters constructor ty with
            | theorem -> Some theorem
            | exception Unfilled -> None in
          let own = List.filter (fun constructor -> type_equal (result (type_of constructor)) ty) constructors in
          match if sorts = [] then None else List.find_map built own with
          | Some theorem -> theorem
          | None ->
              Refusal.refuse ("inhabitance: found no value of the declared type: the bounded search builds one from constructors "
                              ^ "and the constants defined beside the types it depends on, and inhabitants of the type "
                              ^ "parameters, and assumes no concrete type inhabited; a datatype is instead inhabited on "
                              ^ "condition of the fields of its first constructor holding no value of its type, or else of "
                              ^ "the other fields of the first whose arguments of its type the search builds, and a "
                              ^ "comprehension type may be empty")
