(** The one answer the elaborator and the printer share about dictionaries. *)

[@@@warning "+4"]

open Kernel

(** Every unary type an evaluation meets is asked about, so the constructor's
    name is looked up as spelt rather than parsed: a kernel name that is no
    identifier of the surface language names no class. *)
let class_of (context : Syntax_context.t) ty =
  match ty with
  | Type_application ({ name; _ }, [ _ ], _) ->
      Option.map (fun (class_ : Class_registry.t) -> class_.name)
        (Class_registry.find_spelt context.Syntax_context.classes name)
  | Type_variable _ | Type_application _ -> None

let arguments (context : Syntax_context.t) name =
  Class_registry.dictionaries context.Syntax_context.classes name

(** Diagnostics here name a type before {!Printer} exists to render one: the
    printer reads this module, so this module cannot read the printer. *)
let rec show ty =
  match ty with
  | Type_variable name -> name
  | Type_application (s, [ domain; result ], _) when symbol_equal s Syntax.function_symbol -> "(" ^ show domain ^ " → " ^ show result ^ ")"
  | Type_application ({ name; _ }, [], _) -> name
  | Type_application ({ name; _ }, arguments, _) -> name ^ " " ^ String.concat " " (List.map show arguments)

(** An instance's constant is a function of its context and nothing else, so
    every argument it takes is a dictionary to be found in turn. *)
let rec strip ty =
  match ty with
  | Type_application (s, [ domain; result ], _) when symbol_equal s Syntax.function_symbol ->
      let arguments, final = strip result in
      (domain :: arguments, final)
  | Type_variable _ | Type_application _ -> ([], ty)

(** A hierarchy is short, but a malformed registry could still describe a
    cycle, and resolution recurses through instance contexts. *)
let depth_limit = 32

(** The diagnostic for an instance that the ancestry declares and no import
    makes visible, which names the instance and so the theory declaring it. *)
let not_visible ~type_class ~at (hidden : Class_registry.instance) =
  "the instance " ^ Ident.basename type_class ^ " " ^ at ^ " is " ^ Ident.to_string hidden.name
  ^ ", which is not visible here: import the theory that declares it"

(** Each coercion carries a dictionary one step up the hierarchy, and its
    type says at which type variable, so the chain needs no annotation. *)
let coerce signature term constant =
  let name = Ident.to_string constant in
  let domain, _ = Syntax.destruct_function_type (constant_type signature name) in
  let theta = Syntax.type_match domain (type_of term) [] in
  make_application (make_constant signature (name, theta), term)

(** Whether a variable is a dictionary a sort introduced: one of a class at
    a type variable, under the name {!Instance_spec.dictionary_name} gives
    that constraint. A statement's coherence premises make such dictionaries
    agree on their shared ancestors, so they do not compete. *)
let sorted (context : Syntax_context.t) (variable, ty) =
  match class_of context ty, ty with
  | Some type_class, Type_application (_, [ Type_variable carrier ], _) ->
      variable = Instance_spec.dictionary_name ~type_class carrier
  | (Some _ | None), (Type_variable _ | Type_application _) -> false

(** Routes to one ancestor in canonical order: the shortest first, then by
    the coercions taken and the variable they start from. Resolution takes
    the first, and a coherence premise equates each other with it. *)
let canonical_order routes =
  List.sort (fun (a, _, left) (b, _, right) ->
      let comparison = Class_registry.compare_routes left right in
      if comparison <> 0 then comparison else String.compare a b) routes

let resolve ?(coherent_parents = false) (context : Syntax_context.t) ~scope target =
  let signature = context.Syntax_context.signature in
  let state = context.Syntax_context.classes in
  let ( let* ) = Result.bind in
  let coerce = coerce signature in
  let rec find depth visiting target =
    Work_budget.step ();
    if depth > depth_limit then Error ("resolving " ^ show target ^ " needs too many instances")
    else if List.exists (type_equal target) visiting then
      Error ("cyclic instance context while resolving " ^ show target)
    else
      match target with
      | Type_application ({ name = c; _ }, [ argument ], _) -> (
          let type_class = Ident.of_string c in
          let apply (instance : Class_registry.instance) =
            let arguments, result = strip instance.ty in
            let theta = Syntax.type_match result target [] in
            let* dictionaries =
              List.fold_left
                (fun acc argument ->
                  let* acc = acc in
                  let* dictionary = find (depth + 1) (target :: visiting) (substitute_types theta argument) in
                  Ok (dictionary :: acc))
                (Ok []) arguments in
            Ok (Syntax.make_applications
                  (make_constant signature (Ident.to_string instance.name, theta),
                   List.rev dictionaries)) in
          let derive missing =
            let candidates = Class_registry.generic_instances state ~type_class in
            let found = List.filter_map (fun instance ->
                Work_budget.step ();
                match apply instance with
                | Ok term -> Some (Ident.to_string instance.Class_registry.name, term)
                | Error _ -> None) candidates in
            let distinct = List.fold_left (fun kept (name, term) ->
                if List.exists (fun (_, other) -> Kernel.alpha_equal term other) kept then kept
                else kept @ [name, term]) [] found in
            match distinct with
            | [] -> Error missing
            | [_, dictionary] -> Ok dictionary
            | candidates -> Error ("more than one generic instance can resolve " ^ show target ^ ": "
                ^ String.concat ", " (List.map fst candidates)) in
          (* The dictionaries of [scope] at the carrier itself, each
             reached from a variable carrying the class or a subclass. A
             variable already carrying the class is preferred to one
             reached by coercion, so an order and a preorder on the same
             carrier do not compete. *)
          let local () =
            let candidates =
              List.filter_map
                (fun (variable, ty) ->
                  match (class_of context ty, ty) with
                  | Some from, Type_application (_, [ carrier ], _) when type_equal carrier argument ->
                      Some (variable, ty, from)
                  | (Some _ | None), (Type_variable _ | Type_application _) -> None)
                scope in
            let exact = List.filter (fun (_, _, from) -> from = type_class) candidates in
            let candidates = if exact = [] then candidates else exact in
            let routes = List.rev (List.fold_left (fun found (variable, ty, from) ->
                match Class_registry.coercion state ~from ~into:type_class with
                | Unreachable -> found
                | Unique route -> (variable, ty, route) :: found) [] candidates) in
            (* A class declaration's parents agree by the equations its
               package adds, and a sort's dictionaries by the coherence
               premises a statement takes; any others may differ. *)
            let agreed = coherent_parents
              || List.for_all (fun (variable, ty, _) -> sorted context (variable, ty)) routes in
            let routes = if agreed then canonical_order routes else routes in
            let dictionaries =
              List.map
                (fun (variable, ty, route) -> variable, List.fold_left coerce (make_variable (variable, ty)) route)
                routes in
            (* A variable in scope twice offers one dictionary, not two. *)
            let distinct = List.fold_left (fun kept (variable, dictionary) ->
                if List.exists (fun (_, seen) -> Kernel.alpha_equal seen dictionary) kept then kept
                else kept @ [variable, dictionary]) [] dictionaries in
            match distinct with
            | [] -> None
            | [_, only] -> Some (Ok only)
            | (_, first) :: _ when agreed -> Some (Ok first)
            | candidates ->
                let names = List.sort String.compare (List.map fst candidates) in
                let rec listed = function
                  | [] -> "" | [last] -> last | [one; two] -> one ^ " and " ^ two
                  | name :: rest -> name ^ ", " ^ listed rest in
                Some (Error ("more than one dictionary for " ^ show target ^ " is in scope: " ^ listed names)) in
          match argument with
          | Type_application ({ name = head; _ }, _, _) -> (
              (* A dictionary the scope fixes at the carrier is the one the
                 source means there, before any instance: it was fixed at
                 this type to be used, and the reading must not change with
                 which instances the imports make visible. *)
              match local () with
              | Some result -> result
              | None ->
              match Class_registry.find_at state ~type_class argument with
              | Some instance -> apply instance
              | None ->
                  (* A hidden instance is the canonical dictionary at this
                     type; deriving another would elaborate the same source
                     differently in theories that see it. *)
                  match Class_registry.hidden_at state ~type_class argument with
                  | Some hidden -> Error (not_visible ~type_class ~at:(if Class_registry.is_closed hidden then show argument else head) hidden)
                  | None -> derive ("there is no instance " ^ Ident.basename type_class ^ " " ^ head))
          | Type_variable _ -> (
              match local () with
              | Some result -> result
              | None -> derive ("no dictionary for " ^ show target ^ " is in scope")))
      | Type_variable _ | Type_application _ -> Error (show target ^ " is not a class") in
  (* A registry that disagrees with the signature makes the kernel's
     constructors fail; that is still an answer of this function's type. *)
  try find 0 [] target with Refusal.Refused {reason = message; _} ->
    Error ("cannot resolve a dictionary for " ^ show target ^ ": " ^ message)

let coherence (context : Syntax_context.t) dictionaries =
  let state = context.Syntax_context.classes in
  let coerce = coerce context.Syntax_context.signature in
  let sorted = List.fold_left (fun found dictionary -> match dictionary with
      | Variable { var_name = variable; var_ty = ty; _ } when sorted context (variable, ty)
                                    && not (List.exists (fun (seen, _, _) -> seen = variable) found) ->
          found @ Option.to_list (Option.map (fun type_class -> variable, ty, type_class) (class_of context ty))
      | Variable _ | Constant _ | Application _ | Abstraction _ -> found) [] dictionaries in
  let carrier ty = match ty with Type_application (_, [ carrier ], _) -> carrier | Type_variable _ | Type_application _ -> ty in
  let carriers = List.fold_left (fun found (_, ty, _) ->
      if List.exists (type_equal (carrier ty)) found then found else found @ [ carrier ty ]) [] sorted in
  List.concat_map (fun at ->
      let group = List.filter (fun (_, ty, _) -> type_equal (carrier ty) at) sorted in
      let ancestors = Class_registry.superclass_closure state (List.map (fun (_, _, c) -> c) group) in
      List.concat_map (fun ancestor ->
          let routes = List.filter_map (fun (variable, ty, from) ->
              match Class_registry.coercion state ~from ~into:ancestor with
              | Unreachable -> None
              | Unique route -> Some (variable, ty, route)) group in
          match canonical_order routes with
          | [] | [ _ ] -> []
          | (variable, ty, route) :: rest ->
              let value (variable, ty, route) = List.fold_left coerce (make_variable (variable, ty)) route in
              let canonical = value (variable, ty, route) in
              List.map (fun other -> Syntax.make_equation (value other, canonical)) rest) ancestors) carriers

let requirements (context : Syntax_context.t) target =
  let state = context.Syntax_context.classes in
  let ( let* ) = Result.bind in
  let union found more = found @ List.filter (fun (c, v) ->
      not (List.exists (fun (c', v') -> Ident.to_string c = Ident.to_string c' && type_equal v v') found)) more in
  let rec find depth visiting target =
    Work_budget.step ();
    if depth > depth_limit then Error ("resolving " ^ show target ^ " needs too many instances")
    else if List.exists (type_equal target) visiting then
      Error ("cyclic instance context while resolving " ^ show target)
    else
      match target with
      | Type_application ({ name = c; _ }, [ argument ], _) -> (
          let type_class = Ident.of_string c in
          let apply (instance : Class_registry.instance) =
            let arguments, result = strip instance.ty in
            let theta = Syntax.type_match result target [] in
            List.fold_left (fun acc argument ->
                let* acc = acc in
                let* more = find (depth + 1) (target :: visiting) (substitute_types theta argument) in
                Ok (union acc more)) (Ok []) arguments in
          match argument with
          | Type_variable _ -> Ok [ (type_class, argument) ]
          | Type_application ({ name = head; _ }, _, _) -> (
              match Class_registry.find_at state ~type_class argument with
              | Some instance -> apply instance
              | None -> (
                  match Class_registry.hidden_at state ~type_class argument with
                  | Some hidden ->
                      Error (not_visible ~type_class ~at:(if Class_registry.is_closed hidden then show argument else head) hidden)
                  | None ->
                      let found = List.filter_map (fun instance ->
                          match apply instance with Ok needed -> Some needed | Error _ -> None)
                          (Class_registry.generic_instances state ~type_class) in
                      match found with
                      | [ needed ] -> Ok needed
                      | [] -> Error ("there is no instance " ^ Ident.basename type_class ^ " " ^ head)
                      | _ -> Error ("more than one generic instance can resolve " ^ show target))))
      | Type_variable _ | Type_application _ -> Error (show target ^ " is not a class") in
  try find 0 [] target with Refusal.Refused {reason = message; _} ->
    Error ("cannot resolve a dictionary for " ^ show target ^ ": " ^ message)

let hidden_route (context : Syntax_context.t) tm =
  let state = context.Syntax_context.classes in
  let coercion name = List.exists (fun (_, (c : Class_registry.t)) ->
      List.exists (fun (_, projection) -> Ident.to_string projection = name) c.superclasses)
      (Class_registry.classes state) in
  let rec search tm =
    Work_budget.step ();
    match tm with
    | Application (f, x, _) ->
        let here = match Syntax.strip_applications tm with
          | Constant ({ name; _ }, _), [ _ ] when coercion name -> (
              match type_of tm with
              | Type_application ({ name = c; _ }, [ (Type_application ({ name = head; _ }, _, _) as carrier) ], _) ->
                  Option.bind (Ident.of_string_opt c) (fun type_class ->
                      Option.map (fun hidden ->
                          not_visible ~type_class ~at:(if Class_registry.is_closed hidden then show carrier else head) hidden)
                        (Class_registry.hidden_at state ~type_class carrier))
              | Type_variable _ | Type_application _ -> None)
          | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None in
        (match here with Some _ -> here | None -> (match search f with Some _ as found -> found | None -> search x))
    | Abstraction (_, body, _) -> search body
    | Variable _ | Constant _ -> None in
  search tm

type satisfiability = Visible | Hidden_only | Impossible

(* The better of two ways to supply a dictionary, and what supplying both
   of two it needs comes to. *)
let rank = function Visible -> 2 | Hidden_only -> 1 | Impossible -> 0
let better left right = if rank left >= rank right then left else right
let worse left right = if rank left <= rank right then left else right

let satisfiable ?(determined = fun _ -> false) (context : Syntax_context.t) ~scope target =
  let state = context.Syntax_context.classes in
  (* A dictionary of the scope at a compound carrier gives the class there,
     as {!resolve} takes it before any instance. *)
  let scoped type_class argument =
    List.exists (fun (_, ty) ->
        match class_of context ty, ty with
        | Some from, Type_application (_, [ carrier ], _) when type_equal carrier argument -> (
            match Class_registry.coercion state ~from ~into:type_class with
            | Unique _ -> true
            | Unreachable -> false)
        | (Some _ | None), (Type_variable _ | Type_application _) -> false) scope in
  (* A type variable nothing can solve any more stays what it is. *)
  let undetermined = function
    | Type_variable name -> not (determined name)
    | Type_application _ -> false in
  (* An instance at a closed compound type is found only at that type, so a
     type with its head constructor and an undetermined variable in its
     arguments may yet reach it. *)
  let closed_ahead type_class argument = match argument with
    | Type_application ({ name = head; _ }, _, _) when List.exists undetermined (type_variables argument) ->
        Class_registry.closed_at_head state ~type_class ~head
    | Type_variable _ | Type_application _ -> false in
  (* An undetermined type variable can be given a dictionary by a scope;
     a determined one only by this scope or by an instance at every type,
     as {!resolve} gives it. Anything resolution cannot settle, such as a
     cycle, is left possible. *)
  let rec possible depth visiting target =
    Work_budget.step ();
    if depth > depth_limit || List.exists (type_equal target) visiting then Visible
    else match target with
    | Type_application ({ name = c; _ }, [ argument ], _) -> (
        match Ident.of_string_opt c with
        | None -> Visible
        | Some type_class ->
            let applies (instance : Class_registry.instance) =
              let arguments, result = strip instance.ty in
              match Syntax.type_match_opt result target [] with
              | Some theta -> List.fold_left (fun found argument ->
                  worse found (possible (depth + 1) (target :: visiting) (substitute_types theta argument))) Visible arguments
              | None -> Impossible in
            let generic () =
              List.fold_left (fun found instance -> better found (applies instance)) Impossible
                (Class_registry.generic_instances state ~type_class) in
            match argument with
            | Type_variable _ when undetermined argument -> Visible
            | Type_variable _ | Type_application _ when scoped type_class argument -> Visible
            | Type_variable _ -> generic ()
            | Type_application _ -> (
                match Class_registry.find_at state ~type_class argument with
                | Some instance -> applies instance
                | None ->
                    if closed_ahead type_class argument then Visible
                    else better (generic ())
                        (if Class_registry.hidden_at state ~type_class argument <> None then Hidden_only else Impossible)))
    | Type_variable _ | Type_application _ -> Impossible in
  possible 0 [] target

(* No name the surface language reads can begin with this, so a generic
   dictionary never meets a variable the text names. *)
let generic_prefix = "\u{00B7}dictionary_"

let generic (context : Syntax_context.t) v =
  match v with
  | Variable { var_name = name; var_ty = ty; _ } -> String.starts_with ~prefix:generic_prefix name && class_of context ty <> None
  | Constant _ | Application _ | Abstraction _ -> false

let generalise v =
  let name, ty = Syntax.destruct_variable v in
  make_variable ((if String.starts_with ~prefix:generic_prefix name then name else generic_prefix ^ name), ty)

let holes (context : Syntax_context.t) value =
  let generic_free tm = let free = free_variables tm in free <> [] && List.for_all (generic context) free in
  let taken = ref (List.map (fun v -> fst (Syntax.destruct_variable v)) (free_variables value)) in
  let found = ref [] in
  let hole tm =
    match List.find_opt (fun (dictionary, _) -> Kernel.alpha_equal dictionary tm) !found with
    | Some (_, variable) -> variable
    | None ->
        let rec name index =
          let candidate = generic_prefix ^ "hole_" ^ string_of_int index in
          if List.mem candidate !taken then name (index + 1) else candidate in
        let name = name (List.length !found) in
        taken := name :: !taken;
        let variable = make_variable (name, type_of tm) in
        found := (tm, variable) :: !found;
        variable in
  let rec replace tm =
    Work_budget.step ();
    if class_of context (type_of tm) <> None && generic_free tm then hole tm
    else match tm with
      | Application (f, x, _) -> make_application (replace f, replace x)
      | Abstraction (v, body, _) -> make_abstraction (var_term v, replace body)
      | Variable _ | Constant _ -> tm in
  if not (List.exists (generic context) (free_variables value)) then value, []
  else
    let replaced = replace value in
    replaced, List.rev_map snd !found

(** What a dictionary is built from: instance constants applied to
    dictionaries, superclass coercions of dictionaries, and dictionary
    variables. The variables at its leaves, without repetition and in a
    fixed order, or [None] for a term built otherwise. *)
let leaves (context : Syntax_context.t) tm =
  let state = context.Syntax_context.classes in
  (* Sharing source leaves does not certify that two independently proved
     generic conversions construct equal dictionaries. Keep those terms
     explicit in coherence matching. *)
  let instance name = List.exists (fun (_, (i : Class_registry.instance)) ->
      i.head <> None && Ident.to_string i.name = name) (Class_registry.known_instances state) in
  let coercion name = List.exists (fun (_, (c : Class_registry.t)) ->
      List.exists (fun (_, projection) -> Ident.to_string projection = name) c.superclasses)
      (Class_registry.classes state) in
  let rec collect acc tm =
    Work_budget.step ();
    match Syntax.strip_applications tm with
    | Variable { var_ty = ty; _ }, [] when class_of context ty <> None -> Some (tm :: acc)
    | Constant ({ name; _ }, _), [ argument ] when coercion name -> collect acc argument
    | Constant ({ name; _ }, _), arguments when instance name ->
        List.fold_left (fun acc argument -> Option.bind acc (fun acc -> collect acc argument)) (Some acc) arguments
    | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None in
  Option.map (fun found ->
      List.fold_left (fun kept v -> if List.exists (term_equal v) kept then kept else v :: kept) []
        (List.sort compare found) |> List.rev)
    (collect [] tm)

(** A class's constant, a method whose type is the class's parameter, at
    the canonical dictionary of the class at [ty]: [0] at a type with a
    ring structure in scope. *)
let element (context : Syntax_context.t) ~scope ty =
  let signature = context.Syntax_context.signature in
  let constant (type_class : Class_registry.t) name =
    let name = Ident.to_string name in
    match Option.bind (constant_type_opt signature name) Syntax.as_function_type with
    | Some (domain, result) when type_equal result type_class.parameter -> (
        let theta = Syntax.type_match result ty [] in
        match resolve context ~scope (substitute_types theta domain) with
        | Ok dictionary -> Some (make_application (make_constant signature (name, theta), dictionary))
        | Error _ -> None)
    | Some _ | None -> None in
  List.find_map (fun (_, (type_class : Class_registry.t)) -> List.find_map (constant type_class) type_class.methods)
    (Class_registry.classes context.Syntax_context.classes)

let coherent context left right =
  type_equal (type_of left) (type_of right)
  && (Kernel.alpha_equal left right
      || match leaves context left, leaves context right with
         | Some l, Some r -> List.equal term_equal l r
         | _ -> false)

(** A dictionary argument stands for the class of its type and the
    variables at its leaves. *)
let representative context dictionary =
  match leaves context dictionary with
  | None -> None
  | Some variables ->
      let ty = List.fold_right (fun v ty -> Syntax.make_function_type (type_of v, ty)) variables (type_of dictionary) in
      Some (Syntax.make_applications (make_variable ("%dictionary", ty), variables))

let rec normalise context tm =
  Work_budget.step ();
  let head, arguments = Syntax.strip_applications tm in
  let count = match head with Constant ({ name; _ }, _) -> List.length (Class_registry.dictionaries context.Syntax_context.classes name) | Variable _  | Application _ | Abstraction _ -> 0 in
  if count > 0 && List.length arguments >= count then
    Syntax.make_applications (head, List.mapi (fun index argument ->
        if index < count then Option.value ~default:argument (representative context argument)
        else normalise context argument) arguments)
  else
    match tm with
    | Application (f, x, _) -> make_application (normalise context f, normalise context x)
    | Abstraction (v, body, _) -> make_abstraction (var_term v, normalise context body)
    | Variable _ | Constant _ -> tm

let equal_up_to_coherence context left right =
  Kernel.alpha_equal left right || Kernel.alpha_equal (normalise context left) (normalise context right)
