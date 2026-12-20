[@@@warning "+4"]

open Kernel
open Syntax

type presentation = Native_datatype_spec.presentation =
  | Boolean of {falsity : term; truth : term; reflection : term}
  | Option of {none : term; some : term}
  | List of {nil : term; cons : term}
  | Tuple of {constructor : term}
type target = Native_datatype_spec.target = {backend : string; origin : Source.range option}
type connective = Native_datatype_spec.connective = Conjunction | Disjunction
type scan = Native_datatype_spec.scan = Exists | For_all
type operation = Native_datatype_spec.operation = Connective of connective | Scan of scan | Alternative
type law = {operation : operation; fact : Ident.t; theorem : thm; definition : thm; origin : Source.range option}
type entry = {name : Ident.t; source_type : simple_type; presentation : presentation;
              evidence : thm list; laws : law list; answers : (term * term) option; targets : target list;
              origin : Source.range option}
let refuse message = Refusal.refuse ("native mapping: " ^ message)
let keyword = Native_datatype_spec.keyword
let kind = Native_datatype_spec.kind
let rank = function
  | Connective Conjunction -> 0 | Connective Disjunction -> 1 | Scan Exists -> 2 | Scan For_all -> 3
  | Alternative -> 4
let constructors = function
  | Boolean {falsity; truth; _} -> [falsity; truth]
  | Option {none; some} -> [none; some]
  | List {nil; cons} -> [nil; cons]
  | Tuple {constructor} -> [constructor]
let reflection_laws ~falsity ~truth ~reflection =
  [make_equation (make_application (reflection, truth), truth_term);
   make_equation (make_application (reflection, falsity), falsity_term)]
(* Only a function type has a result to descend into. *)
let[@warning "-4"] rec fields ty = match ty with
  | Type_application (symbol, [argument; result], _) when symbol_equal symbol function_symbol -> argument :: fields result
  | _ -> []
(* Only a function type has a result to descend into. *)
let[@warning "-4"] rec result ty = match ty with
  | Type_application (symbol, [_; rest], _) when symbol_equal symbol function_symbol -> result rest
  | _ -> ty
(* The presented constructors' shapes at the source type. *)
let check_types source_type = function
  | Boolean {falsity; truth; reflection} ->
      if not (is_constant falsity && is_constant truth && is_constant reflection) then
        refuse "a Boolean presentation names two constructors and a reflection constant";
      if not (type_equal (type_of falsity) source_type && type_equal (type_of truth) source_type) then
        refuse "Boolean constructors must be nullary values of the source type";
      if term_equal falsity truth then refuse "Boolean false and true must be distinct constructors";
      if not (type_equal (type_of reflection) (make_function_type (source_type, prop_type))) then
        refuse "a Boolean reflection maps the source type to propositions"
  | Option {none; some} ->
      if not (is_constant none && is_constant some) then refuse "an option presentation names two constructors";
      if not (type_equal (type_of none) source_type) then refuse "the absent constructor must be nullary";
      if not (List.length (fields (type_of some)) = 1 && type_equal (result (type_of some)) source_type) then
        refuse "the present constructor must hold exactly one value"
  | List {nil; cons} ->
      if not (is_constant nil && is_constant cons) then refuse "a list presentation names two constructors";
      if not (type_equal (type_of nil) source_type) then refuse "the empty constructor must be nullary";
      (* Any other shape of cons is refused. *)
      (match[@warning "-4"] fields (type_of cons), source_type with
       | [element; tail], Type_application (_, [parameter], _) when
           type_equal element parameter && type_equal tail source_type && type_equal (result (type_of cons)) source_type -> ()
       | _ -> refuse "the cons constructor must prepend the source type parameter to a recursive tail")
  | Tuple {constructor} ->
      if not (is_constant constructor) then refuse "a tuple presentation names its constructor";
      if not (type_equal (result (type_of constructor)) source_type) then
        refuse "the tuple constructor must build the source type";
      if List.length (fields (type_of constructor)) < 2 then refuse "a native tuple needs at least two fields"
(* The short-circuit body of a connective's law, as a lambda abstraction over
   the connective it describes: the value the deciding first argument gives,
   and otherwise the second argument. *)
let connective_body ~falsity ~truth connective operation =
  let deciding, passing = match connective with Conjunction -> falsity, truth | Disjunction -> truth, falsity in
  let b = make_variable ("b", type_of falsity) in
  make_abstraction (operation, make_conjunction (
      make_forall (b, make_equation (make_applications (operation, [deciding; b]), deciding)),
      make_forall (b, make_equation (make_applications (operation, [passing; b]), b))))
(* The short-circuit body of a scan's law, as a lambda abstraction over the
   scan it describes, of type [(α → τ) → σ → τ] for the list type [σ] of
   [nil] and [cons] and the Boolean [τ] of [falsity] and [truth]: its value
   on the empty list, the deciding value on a cons whose head the test
   gives it, and otherwise the scan of the tail. *)
let scan_body ~nil ~cons ~falsity ~truth scan operation =
  let deciding, passing = match scan with Exists -> truth, falsity | For_all -> falsity, truth in
  let empty = passing in
  let test_type, list_type = match[@warning "-4"] fields (type_of operation) with
    | [test; list] -> test, list
    | _ -> refuse "a scan takes a test and a list" in
  let element = match[@warning "-4"] fields test_type with
    | [element] -> element
    | _ -> refuse "a scan's test takes one entry" in
  let test = make_variable ("P", test_type) and head = make_variable ("h", element)
  and tail = make_variable ("t", list_type) in
  let scanned list = make_applications (operation, [test; list]) in
  let cell = make_applications (cons, [head; tail]) in
  let on_cons value result =
    make_forall (test, make_forall (head, make_forall (tail,
        make_implication (make_equation (make_application (test, head), value), make_equation (scanned cell, result))))) in
  make_abstraction (operation, make_conjunction (
      make_forall (test, make_equation (scanned nil, empty)),
      make_conjunction (on_cons deciding deciding, on_cons passing (scanned tail))))
(* The short-circuit body of an option's alternative law, as a lambda
   abstraction over the binary operation it describes: the second operand
   when the first is absent, and otherwise the first. *)
let alternative_body ~none ~some operation =
  let second = make_variable ("b", type_of none) in
  let present = make_variable ("x", List.hd (fields (type_of some))) in
  make_abstraction (operation, make_conjunction (
      make_forall (second, make_equation (make_applications (operation, [none; second]), second)),
      make_forall (present, make_forall (second, make_equation (
          make_applications (operation, [make_application (some, present); second]), make_application (some, present))))))
let closed ?bound control signature theorem =
  Search_control.step control;
  if not (Signature.admits signature theorem && hypotheses theorem = [] && Kernel.context theorem = []
          && Option.fold ~none:true ~some:(fun bound -> World.leq (grade theorem) bound) bound) then
    refuse "evidence must be closed, admitted and available in the requested world"
let law ?control signature ~operation ~fact ~theorem ~origin =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  closed control signature theorem;
  let head, _ = strip_applications (conclusion theorem) in
  let name, _ = match as_constant head with
    Some matched -> matched
    | None -> refuse ("the " ^ keyword operation ^ " law is not headed by a constant") in
  let definition = match Kernel.definition signature name with
    | Some definition -> definition
    | None -> refuse ("the " ^ keyword operation ^ " law " ^ name ^ " has no checked definition") in
  closed control signature definition;
  {operation; fact; theorem; definition; origin}
let bound_operation law = match snd (strip_applications (conclusion law.theorem)) with
  | [operation] -> operation
  | _ -> refuse ("the " ^ keyword law.operation ^ " law has one operand")
(* The law's checked definition is exactly [body], rebuilt over the law's own
   head at the instance the law states. *)
let check_definition law body =
  let head = fst (strip_applications (conclusion law.theorem)) in
  let defined_head, _ = destruct_equation (conclusion law.definition) in
  let substitution = match type_match_opt (type_of defined_head) (type_of head) [] with Some matched -> matched | None -> [] in
  if not (alpha_equal (conclusion (instantiate_type_variables substitution law.definition)) (make_equation (head, body)))
  then refuse ("the " ^ keyword law.operation ^ " law does not have its short-circuit definition over the presented "
               ^ "values")
(* The type of the operations a presentation's laws describe: a Boolean's
   binary connectives, an option's binary alternative, and a list's scans by
   a test answering in the Boolean of [answers]. *)
let operation_type entry = match entry.presentation, entry.answers with
  | (Boolean _ | Option _), _ ->
      Some (make_function_type (entry.source_type, make_function_type (entry.source_type, entry.source_type)))
  | List _, Some (_, truth) ->
      (* Only a type with one parameter presents a list. *)
      (match[@warning "-4"] entry.source_type with
       | Type_application (_, [element], _) ->
           let answer = type_of truth in
           Some (make_function_type (make_function_type (element, answer), make_function_type (entry.source_type, answer)))
       | _ -> None)
  | (List _ | Tuple _), _ -> None
(* A law at the type variables of the source type. A law stated at type
   variables of its own, such as a scan's element, is renamed apart and then
   matched to the operation type the presentation expects; a law that does
   not match is left for {!check_laws} to refuse. *)
let aligned entry law = match operation_type entry with
  | None -> law
  | Some expected ->
      let variables = term_type_variables (conclusion law.theorem) in
      let apart = rename_type_variables_apart ~avoid:(type_variables expected @ variables) variables in
      (match type_match_opt (type_of (Kernel.instantiate apart (bound_operation law))) expected [] with
       | Some substitution ->
           {law with theorem = instantiate_type_variables substitution (instantiate_type_variables apart law.theorem)}
       | None -> law)
(* Each law in order, once: a Boolean's connectives and an option's
   alternative, each a binary operation on the source type, and a list's
   scans, each of a test answering in the Boolean of [answers]; each by the
   short-circuit body rebuilt from the presented constructors and truth
   values. *)
let check_laws ?bound control signature entry =
  ignore (List.fold_left (fun previous law ->
      if rank law.operation <= previous then refuse "a presentation's laws are listed once each, in order";
      rank law.operation) (-1) entry.laws);
  List.iter (fun law -> List.iter (closed ?bound control signature) [law.theorem; law.definition]) entry.laws;
  match entry.presentation, entry.laws, entry.answers with
  | _, [], None -> ()
  | _, [], Some _ -> refuse "only a list binding scans answers in a Boolean"
  | Boolean {falsity; truth; _}, laws, None ->
      List.iter (fun law ->
          let operation = bound_operation law in
          let binary = make_function_type (entry.source_type, make_function_type (entry.source_type, entry.source_type)) in
          if not (type_equal (type_of operation) binary) then
            refuse ("the " ^ keyword law.operation ^ " law describes no binary operation on the source type");
          match law.operation with
          | Connective connective ->
              check_definition law (connective_body ~falsity ~truth connective (make_variable ("operation", binary)))
          | Scan _ -> refuse "only a list presentation binds scan laws"
          | Alternative -> refuse "only an option presentation binds an alternative law") laws
  | Option {none; some}, laws, None ->
      let binary = make_function_type (entry.source_type, make_function_type (entry.source_type, entry.source_type)) in
      List.iter (fun law ->
          if not (type_equal (type_of (bound_operation law)) binary) then
            refuse ("the " ^ keyword law.operation ^ " law describes no binary operation on the source type");
          match law.operation with
          | Alternative -> check_definition law (alternative_body ~none ~some (make_variable ("alternative", binary)))
          | Connective _ -> refuse "only a Boolean presentation binds connective laws"
          | Scan _ -> refuse "only a list presentation binds scan laws") laws
  | List {nil; cons}, laws, Some (falsity, truth) ->
      if not (is_constant falsity && is_constant truth && not (term_equal falsity truth)
              && type_equal (type_of falsity) (type_of truth)) then
        refuse "a list's scans answer in two distinct Boolean values of one type";
      let scan_type = match operation_type entry with
        | Some scan_type -> scan_type
        | None -> refuse "a list presentation's source type has one parameter" in
      List.iter (fun law ->
          if not (type_equal (type_of (bound_operation law)) scan_type) then
            refuse ("the " ^ keyword law.operation ^ " law describes no scan of the source type by a Boolean test");
          match law.operation with
          | Scan scan ->
              check_definition law (scan_body ~nil ~cons ~falsity ~truth scan (make_variable ("scan", scan_type)))
          | Connective _ -> refuse "only a Boolean presentation binds connective laws"
          | Alternative -> refuse "only an option presentation binds an alternative law") laws
  | List _, _ :: _, None -> refuse "a list's scan laws need the Boolean values they answer in"
  | Boolean _, _, Some _ -> refuse "a Boolean's connectives answer in the Boolean itself"
  | Option _, _ :: _, Some _ -> refuse "only a list binding scans answers in a Boolean"
  | Tuple _, _ :: _, _ -> refuse "only a Boolean, option or list presentation binds operation laws"
(* [⊢ ∀vs. (c xs = c' ys) = rhs] for the constructors [c] and [c'] applied
   at the source type to distinct variables, which are exactly [vs] in some
   order: the arguments and [rhs]. *)
let[@warning "-4"] constructor_equation source_type constructor constructor' theorem =
  let quantified, body = strip_forall (conclusion theorem) in
  let arguments head term = match strip_applications term with
    | applied, arguments when term_equal applied head && List.for_all is_variable arguments
                               && type_equal (type_of term) source_type -> Some arguments
    | _ -> None in
  if not (is_equation body) then None
  else
    let equation, rhs = destruct_equation body in
    if not (is_equation equation) then None
    else
      let left, right = destruct_equation equation in
      match arguments constructor left, arguments constructor' right with
      | Some xs, Some ys ->
          let variables = xs @ ys in
          let rec distinct = function
            | [] -> true
            | v :: rest -> not (List.exists (term_equal v) rest) && distinct rest in
          if distinct variables && List.length quantified = List.length variables
             && List.for_all (fun v -> List.exists (term_equal v) variables) quantified
          then Some (xs, ys, rhs) else None
      | _ -> None
(* The freeness of the presented constructors, as statements to prove: each
   ordered pair of distinct constructors, in presentation order, then each
   constructor with fields. *)
let freeness_obligations constructors =
  let pairs = List.concat (List.mapi (fun i c -> List.filteri (fun j _ -> i <> j) constructors |> List.map (fun c' -> c, c'))
      constructors) in
  List.map (fun pair -> `Distinct pair) pairs
  @ List.filter_map (fun c -> if fields (type_of c) = [] then None else Some (`Injective c)) constructors
let proves source_type obligation theorem = match obligation with
  | `Distinct (c, c') ->
      (match constructor_equation source_type c c' theorem with
       | Some (_, _, rhs) -> term_equal rhs falsity_term
       | None -> false)
  | `Injective c ->
      (match constructor_equation source_type c c theorem with
       | Some (xs, ys, rhs) ->
           let conjuncts = strip_conjunctions rhs in
           let expected = List.map2 (fun x y -> make_equation (x, y)) xs ys in
           List.length conjuncts = List.length expected
           && List.for_all (fun equation -> List.exists (alpha_equal equation) conjuncts) expected
       | None -> false)
let free_laws source_type presentation candidates =
  List.map (fun obligation ->
      match List.find_opt (proves source_type obligation) candidates with
      | Some law -> law
      | None -> refuse "the source datatype does not prove the presented constructors free")
    (freeness_obligations (constructors presentation))
let check_targets control targets =
  if targets = [] then refuse "a package requires at least one target";
  ignore (List.fold_left (fun seen (target : target) ->
      Search_control.step control;
      if target.backend = "" || String.length target.backend > 200 || List.mem target.backend seen then
        refuse "target backend identifiers must be nonempty and distinct";
      target.backend :: seen) [] targets)
let check ?bound control signature entry =
  Search_control.step control;
  check_types entry.source_type entry.presentation;
  check_targets control entry.targets;
  List.iter (closed ?bound control signature) entry.evidence;
  check_laws ?bound control signature entry;
  List.iter (fun term ->
      if not (Signature.admits_term signature term) then refuse "a presented constant is foreign to the signature")
    (constructors entry.presentation @ Option.fold ~none:[] ~some:(fun (falsity, truth) -> [falsity; truth]) entry.answers);
  match entry.evidence with
  | cases :: laws ->
      if not (Constructor_coverage.matches ~control entry.source_type (constructors entry.presentation) cases) then
        refuse "the exhaustion evidence does not state exactly the presented constructors";
      (* Exhaustion alone admits constants that cover the type without
         being its free constructors; native constructors are free. *)
      let obligations = freeness_obligations (constructors entry.presentation) in
      let count = List.length obligations in
      if List.length laws < count then refuse "the presented constructors' freeness is not proved";
      let freeness = List.filteri (fun index _ -> index < count) laws
      and laws = List.filteri (fun index _ -> index >= count) laws in
      List.iter2 (fun obligation law ->
          Search_control.step control;
          if not (proves entry.source_type obligation law) then
            refuse "the evidence does not prove the presented constructors free") obligations freeness;
      let expected = match entry.presentation with
        | Boolean {falsity; truth; reflection} -> reflection_laws ~falsity ~truth ~reflection
        | Option _ | List _ | Tuple _ -> [] in
      if not (List.length expected = List.length laws
              && List.for_all2 (fun law theorem -> alpha_equal law (conclusion theorem)) expected laws) then
        refuse "the presentation's laws are not proved as stated"
  | [] -> refuse "a datatype presentation needs its exhaustion evidence"
let make ?control signature ~name ~source_type ~presentation ~evidence ~laws ~answers ~targets ~origin =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let entry = {name; source_type; presentation; evidence; laws; answers; targets; origin} in
  let entry = {entry with laws = List.map (aligned entry) laws} in
  check control signature entry;
  entry
let validate ?control signature entry =
  let control = Search_control.resolve control in
  Search_control.observe control (fun () -> check control signature entry)
let admit ?control ~bound signature entry =
  let control = Search_control.resolve control in
  Search_control.observe control (fun () -> check ~bound control signature entry)
let find entry operation =
  Option.map bound_operation (List.find_opt (fun law -> law.operation = operation) entry.laws)
let target entry ~backend = List.find_opt (fun (target : target) -> target.backend = backend) entry.targets
let at entry ty =
  match type_match_opt entry.source_type ty [] with
  | Some substitution when type_equal (substitute_types substitution entry.source_type) ty ->
      let at = Kernel.instantiate substitution in
      Some (match entry.presentation with
        | Boolean {falsity; truth; reflection} -> Boolean {falsity = at falsity; truth = at truth; reflection = at reflection}
        | Option {none; some} -> Option {none = at none; some = at some}
        | List {nil; cons} -> List {nil = at nil; cons = at cons}
        | Tuple {constructor} -> Tuple {constructor = at constructor})
  | Some _ | None -> None
let map_origins ?control relocate entry =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  {entry with origin = Option.map relocate entry.origin;
              laws = List.map (fun (law : law) -> {law with origin = Option.map relocate law.origin}) entry.laws;
              targets = List.map (fun (target : target) -> {target with origin = Option.map relocate target.origin}) entry.targets}
let describe entry =
  (* A Boolean presentation has its own constants. *)
  let terms = match entry.presentation with
    | Boolean {falsity; truth; reflection} -> [falsity; truth; reflection]
    | (Option _ | List _ | Tuple _) as presentation -> constructors presentation in
  {Target_mapping_package.name = entry.name; origin = entry.origin; types = [entry.source_type];
   terms = terms @ List.map bound_operation entry.laws
           @ Option.fold ~none:[] ~some:(fun (falsity, truth) -> [falsity; truth]) entry.answers;
   evidence = List.mapi (fun index theorem ->
       {Target_mapping_package.label = (if index = 0 then "exhaustion" else "reflection law");
        theorem; origin = None}) entry.evidence
     @ List.concat_map (fun law ->
         let label = keyword law.operation ^ " law" in
         List.map (fun theorem -> {Target_mapping_package.label; theorem; origin = law.origin})
           [law.theorem; law.definition]) entry.laws}
let same control left right =
  Search_control.step control;
  kind left.presentation = kind right.presentation
  && List.equal (fun a b -> a.operation = b.operation && Ident.to_string a.fact = Ident.to_string b.fact)
       left.laws right.laws
  && Option.equal (fun (f, t) (f', t') -> term_equal f f' && term_equal t t') left.answers right.answers
  && List.equal (fun (a : target) (b : target) -> a.backend = b.backend) left.targets right.targets
let provider = Target_mapping_package.provider ~name:"checked-datatype-presentation" ~describe
    ~validate:(fun (context : Target_mapping_package.context) entry ->
        match context.bound with
        | None -> check context.control context.signature entry
        | Some bound -> check ~bound context.control context.signature entry)
    ~same ~map_origins:(fun control relocate entry -> map_origins ~control relocate entry)
let pack = Target_mapping_package.pack provider
let project = Target_mapping_package.project provider

let is_boolean = function
  | Boolean _ -> true
  | Option _ | List _ | Tuple _ -> false

let is_option_of ~none ~some = function
  | Option selected -> Kernel.term_equal selected.none none && Kernel.term_equal selected.some some
  | Boolean _ | List _ | Tuple _ -> false

let is_boolean_with ~truth = function
  | Boolean selected -> Kernel.term_equal selected.truth truth
  | Option _ | List _ | Tuple _ -> false

let is_tuple_of ~constructor = function
  | Tuple selected -> Kernel.term_equal selected.constructor constructor
  | Boolean _ | Option _ | List _ -> false
