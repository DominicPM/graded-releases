[@@@warning "+4"]

open Graded
open Kernel
module J = Graded_wire.Json
module Terms = Map.Make (struct type t = term let compare = term_compare end)
module Symbols = Map.Make (struct type t = constant symbol let compare = symbol_compare end)
module Types = Set.Make (struct type t = simple_type let compare = type_compare end)
module Type_map = Map.Make (struct type t = simple_type let compare = type_compare end)
type position = Spine | Scalar | Nested
module Positions = Set.Make (struct
  type t = simple_type * position
  let compare (left, position) (right, other) =
    let order = type_compare left right in if order = 0 then Stdlib.compare position other else order
end)
type state = Discovered | Selected | Admitted | Failed | Blocked
let state_name = function Discovered -> "discovered" | Selected -> "selected" | Admitted -> "admitted" | Failed -> "failed" | Blocked -> "blocked"
type event = {constant : term; state : state; path : string list;
              implementation : (string * Equation_bundle.origin) option;
              normalisation : Source_normalisation.receipt option; view : string option; problems : Problem.t list}
type symbol = {constant : term; state : state; dependencies : term list; path : string list;
               equations : thm list; implementation : (string * Equation_bundle.origin) option;
               normalisation : Source_normalisation.receipt option;
               specialisation : Source_specialisation.receipt option;
               documentation : Documentation.t option; context : Theory.t option; problems : Problem.t list; constructor : bool;
               generic : term option}
type t = {profile : Compatibility.t; roots : term list; root_views : string option list; symbols : symbol list;
          contexts : Theory.t list; mappings : Mapping.t; operations : Functional_operation.selection;
          inputs : Source_inventory.t option; implementations : Equation_bundle.selection; problems : Problem.t list;
          unresolved : (string * Problem.t list) list}

(* A symbol is a constant, or one specialised at a closed dictionary prefix,
   which shares its name. *)
let constant_name = Symbol_reference.name
let show_type = Symbol_reference.type_text
let reference = Symbol_reference.json
let implementation_json = function
  | None -> J.Null
  | Some (bundle, (origin : Equation_bundle.origin)) -> J.Object ["bundle", J.String bundle;
      "provenance", J.String origin.label;
      "location", Option.fold ~none:J.Null ~some:Problem.location_json origin.source]
let event_json (event : event) = J.Object ["kind", J.String "symbol"; "symbol", reference event.constant;
  "state", J.String (state_name event.state);
  "view", Option.fold ~none:J.Null ~some:(fun name -> J.String name) event.view;
  "implementation", implementation_json event.implementation;
  "normalisation", Option.fold ~none:J.Null ~some:Source_normalisation.json event.normalisation;
  "path", J.Array (List.map (fun s -> J.String s) event.path);
  "problems", J.Array (List.map Problem.json event.problems)]
(* Every plan-level diagnostic: those of the whole plan, then each
   unresolved root's own. *)
let problems plan = plan.problems @ List.concat_map snd plan.unresolved
let successful plan = List.is_empty (problems plan) && List.for_all (fun symbol -> symbol.state = Admitted) plan.symbols

(* What one plan is made from and what it has found so far. *)
module State = struct
  (* What was asked for, fixed for the whole plan. *)
  type request = {
    control : Search_control.t;
    on_event : event -> unit;
    world : World.t;
    max_symbols : int;
    backend : (module Backend.S);
    profile : Compatibility.t;
    contexts : Theory.t list;
    theory : Theory.t;
    environment : Environment.snapshot;
    signature : Signature.t;
    implementations : Equation_bundle.selection;
  }

  (* What the source offers, also fixed once it has been read. *)
  type source = {
    declarations : Source_selection.t;
    mapping_context : Mapping_entry.context;
    mappings : Mapping.t;
    operations : Functional_operation.selection;
    admitted_operations : Functional_operation.selection;
    normaliser : Source_normalisation.t Lazy.t;
    specialiser : Source_specialisation.t Lazy.t;
    source_views : Source_specialisation.views;
    datatypes : (Ident.t * Datatype.t) list;
    constructors : unit Symbols.t;
    irrelevant : simple_type -> bool;
    (* The first origin of a fact below each name, over the theory and its
       contexts in order, made when first wanted; and each name's
       documentation and source span, once asked for. *)
    fact_origins : (string, Source.range) Hashtbl.t Lazy.t;
    spans : (string, Documentation.t option * Source.range option) Hashtbl.t;
  }

  (* What discovery has found, which grows as it reaches more of the graph. *)
  type graph = {
    instantiated : Mapping.t ref;
    specialisations : (Source_specialisation.receipt, Problem.t list) result Terms.t ref;
    attempted_views : (string, (Source_specialisation.receipt, Problem.t list) result) Hashtbl.t;
    viewed_types : bool Type_map.t ref;
    nodes : symbol Terms.t ref;
    plan_problems : Problem.t list ref;
    count : int ref;
    dependency_problems : Problem.t list ref;
    root_problems : Problem.t list ref;
    unresolved : (string * Problem.t list) list ref;
  }

  type t = { request : request; source : source; graph : graph }
end

(* A view family is instantiated at each ground source type it covers when
   the type graph first reaches it; the plan hands on the extended map. *)
let resolve_view_at mapping_context ~contexts instantiated ty =
  Result.bind (Mapping.instantiate mapping_context ~contexts !instantiated ty) (fun extended ->
      instantiated := extended; Mapping_unsigned.resolve mapping_context extended ty)

let resolve_view planning ty =
  let {State.contexts; _} = planning.State.request in
  let {State.mapping_context; _} = planning.State.source in
  resolve_view_at mapping_context ~contexts planning.State.graph.instantiated ty

let requirements planning entry =
  let {State.backend = (module B : Backend.S); profile; _} = planning.State.request in
  Compatibility.require profile (B.requirements ~profile entry)

(* For each name with a fact below it, such as [f] for [f.simps], the first
   origin of such a fact: over [contexts] in order, and their facts in
   order, the first that has one. *)
let fact_origins contexts =
  let found = Hashtbl.create 65536 in
  List.iter (fun context -> List.iter (fun (fact_name, origins) ->
      match origins with
      | [] -> ()
      | origin :: _ ->
          let name = Ident.to_string fact_name in
          String.iteri (fun index character ->
              if character = '.' then
                let prefix = String.sub name 0 index in
                if not (Hashtbl.mem found prefix) then Hashtbl.replace found prefix origin) name)
      (Theory.fact_index context)) contexts;
  found

let create ~control ~on_event ~world ~max_symbols ~implementations ?inputs ~mappings ~operations
    ~registry ~(profile : Compatibility.t) ~contexts theory =
  let backend = match Backend.find registry profile.backend with Some backend -> backend | None -> invalid_arg "profile backend is not registered" in
  let environment = Theory.environment theory in
  let signature = Theory.signature theory in
  let declarations = Source_selection.create ~control ~world ~implementations ~contexts theory in
  let mapping_context = Mapping_entry.context ~control ~world ~original_selection:declarations theory in
  let mapping_problems = match Mapping.validate mapping_context mappings with Ok () -> [] | Error problems -> problems in
  let instantiated = ref mappings in
  (* Natural operations are bound from the checked law facts of the import
     closure, alongside the caller's selected unsigned additions, and array
     operations from the laws of the selected array presentations. *)
  let operations, operation_problems =
    match Functional_operation.with_naturals ~control ~world ~implementations ~contexts theory ~mappings operations with
    | Ok extended -> extended, [] | Error problems -> operations, problems in
  (* Every selected view's own encode and decode are its conversions. With
     view families, additions on their instances are also discovered by
     checked shape at each width the graph reaches. *)
  let additions = Mapping.families mappings <> [] in
  let views = additions || List.exists (fun entry -> Option.is_some (Mapping_unsigned.project entry))
      (Mapping.entries mappings) in
  let operations = if not views then operations else
      Functional_operation.with_views ~world ~implementations ~contexts ~additions theory operations
        ~resolve:(fun ty -> Result.map (Option.map Mapping_unsigned.entry) (resolve_view_at mapping_context ~contexts instantiated ty)) in
  (* An enumeration's equality test whose law reflects equality through the
     selected Boolean is run as the target's own equality, so neither the
     test's body nor what it compares through is planned. *)
  let operations, operation_problems = match Enumeration_equality.find mapping_context mappings theory with
    | Ok [] -> operations, operation_problems
    | Ok tests -> Functional_operation.with_equalities tests operations, operation_problems
    | Error problems -> operations, operation_problems @ problems in
  (* A connective the selected Boolean binds by its short-circuit law is run
     as the target's own short-circuit operator, so its body is not planned
     for its saturated calls. *)
  let operations, operation_problems = match Mapping_presentation.connectives mapping_context mappings with
    | Ok [] -> operations, operation_problems
    | Ok bound -> Functional_operation.with_connectives bound operations, operation_problems
    | Error problems -> operations, operation_problems @ problems in
  (* Likewise a scan the selected list binds by its short-circuit law is run
     as the target's own scan, which stops at the first entry deciding it. *)
  let operations, operation_problems = match Mapping_presentation.scans mapping_context mappings with
    | Ok [] -> operations, operation_problems
    | Ok bound -> Functional_operation.with_scans bound operations, operation_problems
    | Error problems -> operations, operation_problems @ problems in
  (* Likewise an alternative the selected option binds by its short-circuit
     law is run as a match on its first operand, which evaluates the second
     only when the first is absent. *)
  let operations, operation_problems = match Mapping_presentation.alternatives mapping_context mappings with
    | Ok [] -> operations, operation_problems
    | Ok bound -> Functional_operation.with_alternatives bound operations, operation_problems
    | Error problems -> operations, operation_problems @ problems in
  let admitted_operations = if operation_problems = [] then operations else Functional_operation.empty () in
  let normaliser = lazy (Source_normalisation.create ~control ~world ~contexts theory) in
  (* A call of a dictionary-polymorphic helper at a closed dictionary prefix
     is planned as its own symbol, specialised by a checked substitution,
     once per prefix. A prefix that cannot be specialised leaves the
     ordinary call and its dictionary arguments. *)
  let specialiser = lazy (Source_specialisation.create ~control ~world ~implementations ~contexts theory) in
  let source_views = Source_specialisation.views ~control theory in
  let datatypes = Datatype.datatypes (Environment.create environment) in
  let constructors = List.fold_left (fun known (_, (datatype : Datatype.t)) ->
      List.fold_left (fun known (constructor : Datatype.constructor) ->
          (* Only a constant can be a constructor. *)
          match[@warning "-4"] constructor.constant with Constant (symbol, _) -> Symbols.add symbol () known | _ -> known)
        known datatype.constructors) Symbols.empty datatypes in
  let provenance_problems = match inputs with
    | None -> []
    | Some inventory -> List.filter_map (fun context ->
        Search_control.step control;
        if Source_inventory.contains inventory context then None else
          Some (Problem.make Problem.ProvenanceContext
            ("input inventory does not contain the actual checked context " ^ Theory_name.to_string (Theory.name context))))
        (theory :: contexts) in
  let request = {State.control; on_event; world; max_symbols; backend; profile; contexts; theory; environment; signature;
                 implementations} in
  let source = {State.declarations; mapping_context; mappings; operations; admitted_operations; normaliser; specialiser;
                source_views; datatypes; constructors; irrelevant = Functional_ir.irrelevance theory;
                fact_origins = lazy (fact_origins (theory :: contexts)); spans = Hashtbl.create 1024} in
  let graph = {State.instantiated; specialisations = ref Terms.empty; attempted_views = Hashtbl.create 32;
               viewed_types = ref Type_map.empty; nodes = ref Terms.empty;
               plan_problems = ref (mapping_problems @ operation_problems @ provenance_problems); count = ref 0;
               dependency_problems = ref []; root_problems = ref []; unresolved = ref []} in
  {State.request; source; graph}

let specialised planning call =
  let {State.specialiser; _} = planning.State.source in
  let {State.specialisations; _} = planning.State.graph in
  match Terms.find_opt call !specialisations with
  | Some result -> result
  | None ->
      let result = Source_specialisation.specialise (Lazy.force specialiser) call in
      specialisations := Terms.add call result !specialisations; result

let interpreted planning term =
  let {State.control; _} = planning.State.request in
  let {State.specialiser; source_views; _} = planning.State.source in
  let {State.specialisations; attempted_views; _} = planning.State.graph in
  let candidates = Source_specialisation.view_prefixes ~control source_views term in
  candidates
  |> List.find_map (fun (name, call, remaining) ->
      let ambiguous = List.exists (fun (other, candidate, _) ->
          Search_control.step control;
          other <> name && term_equal candidate call) candidates in
      if ambiguous then None else
      let receipt = match Terms.find_opt call !specialisations with
        | Some (Ok receipt) -> Some receipt
        | Some (Error _) | None ->
            let result = match Hashtbl.find_opt attempted_views name with
              | Some result -> result
              | None ->
                  let result = Source_specialisation.specialise_view (Lazy.force specialiser) name in
                  Hashtbl.add attempted_views name result; result in
            (* Only a receipt for this very call is recorded. *)
            (match[@warning "-4"] result with
             | Ok receipt when term_equal (Source_specialisation.call receipt) call ->
                 specialisations := Terms.add call (Ok receipt) !specialisations;
                 Some receipt
             | _ -> None) in
      Option.map (fun _ -> call, remaining) receipt)

(* A helper specialised at closed dictionaries belongs with the instance of
   its last dictionary when that instance's theory sees the helper, as
   [pow] at the natural semiring belongs with that semiring; otherwise with
   its helper. *)
let declaration_context planning actual =
  let {State.declarations; _} = planning.State.source in
  let head, dictionaries = Syntax.strip_applications actual in
  let owner = match List.rev dictionaries with
    | last :: _ -> (match Source_selection.declaring declarations (fst (Syntax.strip_applications last)) with
        (* Only an instance whose theory sees the helper can match on its
           equations' constructors: [count] at the truth values' equality
           stays with [count], since that equality's theory has no lists. *)
        | Source_selection.Theory context when Signature.admits_term (Theory.signature context) head ->
            fst (Syntax.strip_applications last)
        | Theory _ | Foundation | Unretained -> head)
    | [] -> head in
  match Source_selection.declaring declarations owner with
  | Source_selection.Theory context -> Some context
  | Foundation | Unretained -> None

(* A name's documentation, and its span or else the first origin of a fact
   below it, asked of every type instance of a constant: found once per
   name. *)
let span planning name =
  let {State.contexts; theory; _} = planning.State.request in
  let {State.fact_origins; spans; _} = planning.State.source in
  match Hashtbl.find_opt spans name with
  | Some found -> found
  | None ->
      let components = String.split_on_char '.' name in
      (* Kernel primitives also occur in dependency graphs, but their internal
         spellings need not be source identifiers with documentation entries. *)
      let documentation = if not (List.for_all Ident.valid components) then None else
        let entity = {Documentation.kind = Constant; name = Ident.make components} in
        List.find_map (fun context -> Theory.documentation context entity) (theory :: contexts) in
      let primary = match documentation with
        | Some doc -> Some (Documentation.span (Documentation.source doc))
        | None -> Hashtbl.find_opt (Lazy.force fact_origins) name in
      Hashtbl.replace spans name (documentation, primary); documentation, primary

let documentation planning name = fst (span planning name)

let primary planning name = snd (span planning name)

let emit planning (node : symbol) =
  let {State.on_event; _} = planning.State.request in
  on_event {constant = node.constant; state = node.state; path = node.path;
    implementation = node.implementation; normalisation = node.normalisation;
    view = Option.bind node.specialisation Source_specialisation.view; problems = node.problems}

let error planning name code message = Problem.make ?primary:(primary planning name) code message

let grade_problem planning name grade =
  let {State.world; _} = planning.State.request in
  error planning name Problem.Grade ("requires world " ^ World_name.name grade ^
    "; selected world is " ^ World_name.name world)

(* The constructor and field type of a datatype's occurrence of itself at
   arguments other than its own parameters, as [data seq α = Nil | Cons α
   (seq (α × α))] has. *)
let nonuniform_occurrence (datatype : Datatype.t) =
  match datatype.ty with
  | Type_application (head, parameters, _) ->
      let rec other = function
        | Type_variable _ -> false
        | Type_application (symbol, arguments, _) ->
            (symbol_equal symbol head && not (List.equal type_equal arguments parameters)) || List.exists other arguments in
      List.find_map (fun (constructor : Datatype.constructor) ->
          List.find_map (fun argument -> match argument with
              | Datatype.Rec -> None
              | Datatype.Field _ | Datatype.Nested _ ->
                  let field = Datatype.argument_type datatype.ty argument in
                  if other field then Some (Ident.to_string constructor.name, field) else None) constructor.arguments)
        datatype.constructors
  | Type_variable _ -> None

let type_problems planning name types =
  let {State.control; world; max_symbols; theory; _} = planning.State.request in
  let {State.mappings; _} = planning.State.source in
  let {State.instantiated; _} = planning.State.graph in
  let seen = ref Positions.empty and problems = ref [] in
  let rec inspect = function
    | [] -> ()
    | (path, position, ty) :: pending ->
        Search_control.step control;
        if Positions.mem (ty, position) !seen then inspect pending else begin
          if Positions.cardinal !seen >= max_symbols then
            Search_control.exceeded "export type instance limit exceeded";
          seen := Positions.add (ty, position) !seen;
          let refuse code reason = problems := error planning name code
              (reason ^ ": " ^ show_type ty ^ " (" ^ String.concat " → " path ^ ")") :: !problems in
          let children = match ty with
            | Type_variable _ -> []
            (* A proposition is computed only as a result; elsewhere it is
               never evaluated, and is presented by the unit value. *)
            | _ when type_equal ty prop_type ->
                if position = Spine then
                  refuse Problem.Proposition "propositions need an executable Boolean and checked reflection evidence";
                []
            (* A dictionary a selected measure presents is its natural. *)
            | _ when Option.is_some (Mapping.measured_dictionary mappings ty) -> [path, position, Syntax.nat_type]
            | Type_application (symbol, [input; result], _) when symbol_equal symbol Syntax.function_symbol ->
                (match resolve_view planning ty with
                 | Error failed -> problems := List.rev_append failed !problems; []
                 | Ok (Some _) -> refuse Problem.MappingPosition "checked callable views are outside scalar admission"; []
                 | Ok None ->
                     if position = Spine then [path, Scalar, input; path, Spine, result]
                     else [path, Nested, input; path, Nested, result])
            | Type_application (_, arguments, _) ->
                match resolve_view planning ty with
                | Error failed -> problems := List.rev_append failed !problems; []
                | Ok (Some _) ->
                    if position = Nested then refuse Problem.MappingPosition
                        "opaque representations currently require scalar first-order inputs and results";
                    []
                | Ok None ->
                let arguments = List.map (fun ty -> path, Nested, ty) arguments in
                match Datatype_registry.declared_at (Theory.syntax theory).datatypes ty with
                | None ->
                    (match Source_quotient.find theory ty with
                    | Some quotient ->
                        (* Without a selected representation, a quotient is presented
                           by its representatives, which stand where it does. *)
                        (match Source_quotient.validate ~world theory quotient with
                         | Error failed -> problems := List.rev_append failed !problems; arguments
                         | Ok () -> match Mapping.representation !instantiated ty with
                           | None -> (path, Nested, fst (Syntax.destruct_function_type (type_of quotient.projection))) :: arguments
                           | Some _ -> arguments)
                    | None ->
                        (match Source_codata.find theory ty, Source_subtype.find theory ty with
                         (* Codata is presented through its observations, whose index
                            and result types stand inside it. *)
                         | Some codata, _ -> arguments @ List.concat_map (fun (observation : Source_codata.observation) ->
                             List.map (fun ty -> path @ [observation.name], Nested, ty) (observation.indices @ [observation.result]))
                             codata.observations
                         (* A subtype is a nominal wrapper: its carrier stands where it does. *)
                         | None, Some subtype -> (path, position, snd (Syntax.destruct_function_type (type_of subtype.Subtype.rep))) :: arguments
                         | None, None -> refuse Problem.Type "no datatype representation or checked target mapping"; arguments))
                | Some datatype when Option.is_some (nonuniform_occurrence datatype) ->
                    (* Inspecting the instances of a recursive occurrence at other
                       arguments would not end: each is the last one's pair. *)
                    let constructor, field = Internal_error.expected "a nonuniform occurrence" (nonuniform_occurrence datatype) in
                    refuse Problem.NonuniformDatatype
                      (Printf.sprintf "%s is nonuniform: its constructor %s holds %s, an occurrence of the datatype at \
                                       other arguments than its parameters, which no target program states"
                         (show_type datatype.ty) constructor (show_type field));
                    arguments
                | Some datatype ->
                    (* Only the argument types are inspected, so only they are
                       instantiated, not the datatype's theorems. *)
                    let instance = substitute_types (Syntax.type_match datatype.ty ty []) in
                    arguments @ List.concat_map (fun (constructor : Datatype.constructor) ->
                        List.filter_map (function
                            | Datatype.Rec -> None
                            (* A nested argument is its container holding the datatype. *)
                            | Datatype.Nested _ as argument ->
                                Some (path @ [Ident.to_string constructor.name], Nested, instance (Datatype.argument_type datatype.ty argument))
                            | Field field -> Some (path @ [Ident.to_string constructor.name], Nested, instance field))
                          constructor.arguments) datatype.constructors in
          inspect (List.rev_append (List.rev children) pending)
        end in
  inspect (List.map (fun ty -> [name], Spine, ty) types);
  List.rev !problems

(* A comprehension with a selected view is presented by that view alone. *)
let viewed planning ty =
  let {State.viewed_types; _} = planning.State.graph in
  match Type_map.find_opt ty !viewed_types with
  | Some known -> known
  | None ->
      let known = match resolve_view planning ty with Ok None -> false | Ok (Some _) | Error _ -> true in
      viewed_types := Type_map.add ty known !viewed_types; known

let term_dependencies planning pending =
  let {State.control; world; theory; _} = planning.State.request in
  let {State.mappings; admitted_operations; normaliser; irrelevant; _} = planning.State.source in
  let {State.dependency_problems; _} = planning.State.graph in
  let seen = Term_nodes.create 64 and found = ref Terms.empty and types = ref Types.empty in
  let naturals = ref Terms.empty in
  let rec visit = function
    | [] -> ()
    | term :: rest ->
        Search_control.poll control;
        (* A proposition or predicate inside an executed term is erased, so
           nothing in it runs; a body that is one is still examined, and its
           definition refused for its result. A parameter of such a type,
           such as the set a class operation reads its type from, is an
           input, never a result. *)
        if Term_nodes.mem seen term
           || (irrelevant (type_of term) && (is_variable term || not (List.exists (( == ) term) pending)))
        then visit rest else (
          Term_nodes.add seen term ();
          types := Types.add (type_of term) !types;
          match Functional_operation.match_call ~control ~allow_partial:true admitted_operations term with
          | Ok (Some call) ->
              Option.iter (fun quotient -> Option.iter (fun helper ->
                  Search_control.step control; found := Terms.add helper () !found)
                  (Source_quotient_operation.helper quotient))
                (Functional_operation.quotient (Functional_operation.operation call));
              visit (Functional_operation.operands call @ rest)
          | Error problems ->
              dependency_problems := List.rev_append problems !dependency_problems; visit rest
          | Ok None ->
          (* A local definition, a representation or a characterised
             restriction is no call: only its parts are executed. *)
          match Local_definition.recognise ~world (Theory.signature theory) term with
          | Some definition -> visit (definition.value :: definition.body :: rest)
          | None ->
          (* A dictionary of a measured type built by instances, closed or
             over dictionary variables, may be presented by its natural, the
             measure's value at it with the instance's operation dispatched,
             or passed to its measure as it is. *)
          let dispatched natural = match Source_normalisation.dispatch_conversion (Lazy.force normaliser) natural with
            | Ok (Some conversion) -> Some (Syntax.right_side (conclusion conversion)) | Ok None | Error _ -> None in
          match Option.bind (Mapping.presented_natural mappings term) dispatched with
          | Some natural when not (Terms.mem natural !naturals) ->
              naturals := Terms.add natural () !naturals; visit (natural :: term :: rest)
          | Some _ | None ->
          (* A measure's value only reads its dictionary's natural. *)
          match Mapping.measured mappings term with
          | Some (_, dictionary) -> visit (dictionary :: rest)
          | None ->
          match Source_subtype.represent theory term with
          | Some (_, element) when not (viewed planning (type_of element)) -> visit (element :: rest)
          | _ ->
          let restriction = match Source_subtype.find theory (type_of term) with
            | Some _ when not (viewed planning (type_of term)) ->
                let dispatch term = match Source_normalisation.dispatch_conversion (Lazy.force normaliser) term with
                  | Ok conversion -> conversion | Error _ -> None in
                Source_subtype.restrict ~control ~world ~dispatch theory term
            | Some _ | None -> None in
          match restriction with
          | Some restriction -> visit (restriction.value :: rest)
          | None ->
          (* An observation applied to its value and indices is no call. *)
          match Source_codata.observe theory term with
          | Some (_, _, observed, indices) -> visit (observed :: indices @ rest)
          | None ->
          match interpreted planning term with
          | Some (call, arguments) ->
              found := Terms.add call () !found; visit (arguments @ rest)
          | None -> match Source_specialisation.prefix theory term with
          | Some (call, arguments) when Result.is_ok (specialised planning call) ->
              found := Terms.add call () !found; visit (arguments @ rest)
          | _ -> match term with
          | Constant _ -> found := Terms.add term () !found; visit rest
          | Application (f, x, _) -> visit (f :: x :: rest)
          | Abstraction (_, body, _) -> visit (body :: rest)
          | Variable _ -> visit rest) in
  visit pending;
  List.map fst (Terms.bindings !found), Types.elements !types

(* A constant characterised as an element of a comprehension, such as a
   class instance [rep eq_nat = bundle], is its own presentation: the
   equation [c x̄ = c x̄], whose body is the restriction to its carrier
   value, so its executable parts are the value's. *)
(* Only a constant can be a restriction. *)
let[@warning "-4"] restriction_equation planning actual =
  let {State.control; world; theory; signature; _} = planning.State.request in
  match actual with
  | Constant (symbol, _) ->
      Option.bind (definition signature symbol.name) (fun specification ->
          let quantified, _ = Syntax.strip_forall (conclusion specification) in
          let rec split ty = match Syntax.as_function_type ty with
            | Some (argument, result) -> let arguments, result = split result in argument :: arguments, result
            | None -> [], ty in
          let arguments, _ = split (type_of actual) in
          if List.compare_lengths arguments quantified < 0 then None else
          let parameters = List.map2 (fun variable ty -> make_variable (fst (Syntax.destruct_variable variable), ty))
              quantified (List.filteri (fun index _ -> index < List.length quantified) arguments) in
          let applied = Syntax.make_applications (actual, parameters) in
          if viewed planning (type_of applied) then None else
          Option.map (fun _ -> applied, Logic.generalise_list parameters (reflexivity applied))
            (Source_subtype.restrict ~control ~world theory applied))
  | _ -> None

(* A comprehension's representation map used as a value is presented by
   [rep x = rep x], whose body reads the element's carrier value. *)
(* Only a constant can be a representation. *)
let[@warning "-4"] representation_equation planning actual =
  let {State.theory; _} = planning.State.request in
  match actual with
  | Constant _ ->
      (match Syntax.as_function_type (type_of actual) with
       | Some (argument, _) when not (viewed planning argument) ->
           (match Source_subtype.find theory argument with
            | Some subtype when term_equal subtype.rep actual ->
                let element = make_variable ("x", argument) in
                let applied = make_application (actual, element) in
                Some (applied, Logic.generalise_list [element] (reflexivity applied))
            | Some _ | None -> None)
       | Some _ -> None
       | None -> None)
  | _ -> None

(* The representation map of a record, such as a class's operations
   record, is presented by its constructor's specification
   [∀x̄. rep (C x̄) = (x₁, …, xₙ)]: a record is a datatype of one
   constructor, so this is an equation on constructor patterns. *)
(* Only a constant can be a record representation. *)
let[@warning "-4"] record_representation planning actual =
  let {State.signature; _} = planning.State.request in
  let {State.datatypes; _} = planning.State.source in
  match actual with
  | Constant (symbol, _) ->
      (match Syntax.as_function_type (type_of actual) with
       | None -> None
       | Some (Type_application (declared, _, _), _) ->
           (match Subtype.declared signature declared with
            | Some generic when (match generic.rep with Constant (rep, _) -> symbol_equal rep symbol | _ -> false) ->
                (match List.find_opt (fun (_, (datatype : Datatype.t)) -> match datatype.ty with
                     | Type_application (other, _, _) -> symbol_equal declared other
                     | Type_variable _ -> false) datatypes with
                 | Some (_, {constructors = [{constant = Constant (constructor, _); _}]; _}) ->
                     Option.bind (definition signature constructor.name) (fun recorded ->
                         (* A specification records its predicate applied to the constant. *)
                         let recorded = match conclusion recorded with
                           | Application (Abstraction _, _, _) ->
                               equality_modus_ponens (Conversion.beta_reduction (conclusion recorded)) recorded
                           | _ -> recorded in
                         let _, equation = Syntax.strip_forall (conclusion recorded) in
                         match Syntax.strip_applications (Syntax.left_side equation) with
                         | Constant (head, _), [_] when symbol_equal head symbol ->
                             let theta = Syntax.type_match (type_of generic.rep) (type_of actual) [] in
                             Some (instantiate_type_variables theta recorded)
                         | _ -> None
                         | exception Refusal.Refused _ -> None)
                 | _ -> None)
            | _ -> None)
       | Some _ -> None)
  | _ -> None

(* The equality tests by which compiling a presentation matches its literal
   patterns, one for each literal type ({!Literal_equality.find}): the code
   runs them though no clause names them. They are found where recovery
   compiles the patterns, in the declaring theory. A type without one leaves
   the presentation for its compilation to refuse. *)
let literal_tests planning entry actual =
  let {State.theory; signature; _} = planning.State.request in
  let syntax = Option.fold ~none:(Theory.syntax theory) ~some:Theory.syntax (declaration_context planning actual) in
  let syntax = {syntax with Syntax_context.signature = signature} in
  let substitution = Syntax.type_match entry.Code_registry.presentation.signature (type_of actual) [] in
  let rec literals = function
    | Match_spec.Literal literal -> [type_of (instantiate substitution literal)]
    | Variable _ -> []
    | Constructor (_, children) -> List.concat_map literals children
    | And (first, second) | Or (first, second) -> literals first @ literals second
    | As (pattern, _) | When (pattern, _) -> literals pattern in
  List.concat_map (fun (clause : Match_spec.clause) -> List.concat_map literals clause.arguments)
    entry.presentation.clauses
  |> List.sort_uniq type_compare
  |> List.filter_map (fun ty -> match Literal_equality.find syntax ty with
      | Ok found -> Some found.Literal_equality.test
      | Error _ -> None)

let entry_dependencies planning entry actual =
  let substitution = Syntax.type_match entry.Code_registry.presentation.signature (type_of actual) [] in
  let self = instantiate substitution (make_variable (entry.symbol.name, entry.presentation.signature)) in
  let transform term = substitute [actual, to_variable self] (instantiate substitution term) in
  let pending = List.concat_map (fun (clause : Match_spec.clause) ->
      clause.body :: Option.to_list clause.guard @ List.concat_map Match_spec.terms clause.arguments)
      entry.presentation.clauses |> List.map transform in
  let tests = literal_tests planning entry actual in
  let dependencies, types = term_dependencies planning (pending @ tests) in
  dependencies, types, substitution, tests

let normalise planning ?implementation actual equations origin =
  let {State.world; signature; _} = planning.State.request in
  let {State.normaliser; _} = planning.State.source in
  if not (List.for_all (fun theorem -> World.leq (Kernel.grade theorem) world) equations) then None, [] else
  (* Guarded declaration equations retain their original presentation; this
     bounded dispatch interface accepts unconditional equation families. *)
  match Equation_bundle.entry signature ~constant:actual ~equations ~origin with
  | Error _ -> None, []
  | Ok entry -> match Source_normalisation.rewrite_entry (Lazy.force normaliser) ?implementation entry with
      | Ok None when Option.is_none implementation ->
          (match Source_normalisation.eta_expand_alias (Lazy.force normaliser) entry with
           | Ok receipt -> receipt, [] | Error problems -> None, problems)
      | Ok (Some receipt) when Option.is_none implementation ->
          (match Source_normalisation.eta_expand_after_dispatch (Lazy.force normaliser) receipt with
           | Ok expanded -> Some (Option.value ~default:receipt expanded), []
           | Error problems -> None, problems)
      | Ok receipt -> receipt, []
      | Error problems -> None, problems

let capability planning name symbol =
  let {State.environment; _} = planning.State.request in
  match Code_registry.find environment.code symbol with
  | None -> []
  | Some entry -> match requirements planning entry with
    | Ok () -> [] | Error missing -> [error planning name Problem.Capability ("profile lacks " ^ String.concat ", " missing)]

(* The projection of a quotient presented by its representatives is its
   constructor. *)
let presents_quotient planning actual =
  let {State.theory; _} = planning.State.request in
  let {State.instantiated; _} = planning.State.graph in
  match Source_quotient.projection theory actual with
  | Some quotient -> Option.is_none (Mapping.representation !instantiated quotient.ty)
  | None -> false

(* The specialised equation [∀xs. f D xs = body] keys the symbol [f D]. *)
let specialised_node planning (node : symbol) actual =
  let {State.world; signature; _} = planning.State.request in
  let name = constant_name actual in
  match specialised planning actual with
  | Error problems -> {node with state = Failed; problems}
  | Ok receipt ->
      let origin = (Source_specialisation.source receipt).origin in
      let equations = (Source_specialisation.entry receipt).equations in
      match Equation_bundle.entry signature ~constant:actual ~equations ~origin with
      | Error problems -> {node with state = Failed; problems}
      | Ok entry ->
          let normalisation, normalisation_problems = normalise planning actual equations origin in
          let terms, equations = Option.fold ~none:(entry.terms, equations)
              ~some:(fun receipt -> let entry = Source_normalisation.entry receipt in entry.terms, entry.equations) normalisation in
          let dependencies, types = term_dependencies planning terms in
          let grade = List.fold_left (fun grade theorem -> World.join grade (Kernel.grade theorem))
              (term_support actual) equations in
          let problems = if World.leq grade world then [] else [grade_problem planning name grade] in
          (* Only a constant head has a capability to check. *)
          let[@warning "-4"] problems = match fst (Syntax.strip_applications actual) with
            | Constant (symbol, _) -> capability planning name symbol @ problems | _ -> problems in
          {node with state = Selected; dependencies; equations; normalisation;
            specialisation = Some receipt;
            problems = normalisation_problems @ type_problems planning name types @ problems}

(* A selected type instance of a declaration also plans the declaration's
   generic constant, so that one native item may run every instance (see
   {!Functional_program.shared_instances}). The generic constant is no
   dependency: if it fails, the instance keeps its own item. A mapped
   generic constant is not planned so: no instance shares a mapped item, so
   it would run nothing, and would only seem to use its mapping. *)
(* Only a selected constant can have a generic form. *)
let[@warning "-4"] generic_form planning (node : symbol) =
  let {State.signature; _} = planning.State.request in
  let {State.constructors; _} = planning.State.source in
  let {State.instantiated; _} = planning.State.graph in
  match node.constant with
  | Constant (symbol, _) when node.state = Selected && node.problems = [] && not node.constructor
        && Option.is_none node.specialisation && not (Symbols.mem symbol constructors)
        && Option.is_none (Mapping.operation !instantiated node.constant) ->
      let name, _ = Syntax.destruct_constant node.constant in
      (match make_constant signature (name, []) with
       | exception Refusal.Refused _ -> None
       | declared when term_equal declared node.constant -> None
       | declared when Option.is_some (Mapping.operation !instantiated declared) -> None
       | declared -> Some declared)
  | _ -> None

let implementation_node planning name (node : symbol) actual (selected : Equation_bundle.instance) =
  let {State.world; environment; _} = planning.State.request in
  let {State.constructors; _} = planning.State.source in
  let normalisation, normalisation_problems = normalise planning ~implementation:(selected.bundle, selected.origin)
      actual selected.equations selected.origin in
  let terms, equations = Option.fold ~none:(selected.terms, selected.equations)
      ~some:(fun receipt -> let entry = Source_normalisation.entry receipt in entry.terms, entry.equations) normalisation in
  let dependencies, types = term_dependencies planning terms in
  let grade = List.fold_left (fun grade theorem -> World.join grade (Kernel.grade theorem))
      (term_support actual) selected.equations in
  let problems = if World.leq grade world then [] else [grade_problem planning name grade] in
  let problems = if Symbols.mem (Syntax.symbol_of_constant actual) constructors then
      error planning name Problem.EquationConstructor "datatype constructors cannot be replaced by code equations" :: problems else problems in
  let problems = match Code_registry.find environment.code (Syntax.symbol_of_constant actual) with
    | None -> problems
    | Some entry -> match requirements planning entry with Ok () -> problems | Error missing ->
        error planning name Problem.Capability ("profile lacks " ^ String.concat ", " missing) :: problems in
  {node with state = Selected; dependencies; equations; normalisation;
    implementation = Some (selected.bundle, selected.origin); problems = normalisation_problems @ type_problems planning name types @ problems}

(* An observation used as a function value is the function
   applying it to its value and indices: its equation is
   reflexivity, and its body an observation call. *)
let observation_node planning name (node : symbol) actual =
  let {State.world; theory; _} = planning.State.request in
  let codata, observation = Internal_error.expected "Source_codata.observation" (Source_codata.observation theory actual) in
  let value = make_variable ("value", codata.ty) in
  let indices = List.mapi (fun position ty -> make_variable ("index_" ^ string_of_int position, ty))
      observation.indices in
  let equation = Logic.generalise_list (value :: indices)
      (Conversion.reflexive (Syntax.make_applications (actual, value :: indices))) in
  let grade = term_support actual in
  {node with state = Selected; equations = [equation];
    problems = if World.leq grade world then [] else [grade_problem planning name grade]}

(* A corecursive construction is presented by its observation
   equations, without unfolding its corecursor. *)
let corecursion_node planning name (node : symbol) actual =
  let {State.world; theory; _} = planning.State.request in
  match Internal_error.expected "Source_corecursion.find" (Source_corecursion.find theory actual) with
   | Error problems -> {node with state = Failed; problems}
   | Ok construction ->
       let dependencies, types = term_dependencies planning
           (List.map (fun (field : Source_corecursion.field) -> field.body) construction.fields) in
       let grade = World.join (term_support actual) (Kernel.grade construction.equations) in
       let problems = if World.leq grade world then [] else [grade_problem planning name grade] in
       {node with state = Selected; dependencies; equations = [construction.equations];
         problems = type_problems planning name types @ problems}

let undeclared_node planning name (node : symbol) actual symbol =
  let {State.world; theory; _} = planning.State.request in
  let {State.normaliser; _} = planning.State.source in
  match (match restriction_equation planning actual with
      | Some _ as found -> found | None -> representation_equation planning actual) with
   | Some (applied, equation) ->
       let dependencies, types = term_dependencies planning [applied] in
       let grade = World.join (term_support actual) (Kernel.grade equation) in
       {node with state = Selected; dependencies; equations = [equation];
         problems = type_problems planning name types @ (if World.leq grade world then [] else [grade_problem planning name grade])}
   | None ->
   match record_representation planning actual with
   | Some equation ->
       let dependencies, types = term_dependencies planning
           [Syntax.right_side (snd (Syntax.strip_forall (conclusion equation)))] in
       let grade = World.join (term_support actual) (Kernel.grade equation) in
       {node with state = Selected; dependencies; equations = [equation];
         problems = type_problems planning name types @ (if World.leq grade world then [] else [grade_problem planning name grade])}
   | None ->
   let dispatch term = match Source_normalisation.dispatch_conversion (Lazy.force normaliser) term with
     | Ok conversion -> conversion | Error _ -> None in
   match Source_quotient_lift.find ~world ~dispatch theory actual with
   | Some lift ->
       let dependencies, types = term_dependencies planning [lift.result] in
       {node with state = Selected; dependencies; equations = [lift.law];
         problems = type_problems planning name types @ capability planning name symbol}
   | None ->
   (* The codata package's map of a nested observation's
      layer is presented by its checked constructor equations. *)
   match Source_codata.mapping theory actual with
   | Some equations ->
       let dependencies, types = term_dependencies planning (List.map (fun equation ->
           Syntax.right_side (snd (Syntax.strip_forall (conclusion equation)))) equations) in
       let grade = List.fold_left (fun grade equation -> World.join grade (Kernel.grade equation))
           (term_support actual) equations in
       {node with state = Selected; dependencies; equations;
         problems = type_problems planning name types @ (if World.leq grade world then [] else [grade_problem planning name grade])}
   | None ->
   (* A constant whose own support exceeds the world, such as a classical
      specification, has no presentation in it: its grade is the reason. *)
   let grade = term_support actual in
   let problem = if World.leq grade world then
       error planning name Problem.Implementation ("no executable presentation for " ^ name)
     else grade_problem planning name grade in
   {node with state = Failed; problems = [problem]}

let registered_node planning name (node : symbol) actual entry =
  let {State.world; signature; _} = planning.State.request in
  let {State.dependency_problems; _} = planning.State.graph in
  Code_registry.validate signature entry;
  let dependencies, types, substitution, tests = entry_dependencies planning entry actual in
  let equations = instantiate_type_variables substitution entry.equations in
  let witnesses = List.map (instantiate_type_variables substitution) entry.witnesses in
  let grade = List.fold_left (fun accumulated theorem -> World.join accumulated (Kernel.grade theorem))
      (World.join (term_support actual) (Kernel.grade equations)) witnesses in
  let problems = if World.leq grade world then [] else
      [grade_problem planning name grade] in
  let problems = match requirements planning entry with Ok () -> problems | Error missing ->
      error planning name Problem.Capability ("profile lacks " ^ String.concat ", " missing) :: problems in
  let origin = {Equation_bundle.label = "default source equations for " ^ name; source = primary planning name} in
  let normalisation, normalisation_problems = if World.leq grade world then
      normalise planning actual [equations] origin else None, [] in
  let dependencies, types, equations = Option.fold ~none:(dependencies, types, [equations])
      ~some:(fun receipt -> let entry = Source_normalisation.entry receipt in
        (* Diagnostics from the superseded equation do not describe the
           checked normalized body that will actually be recovered. *)
        dependency_problems := [];
        let dependencies, types = term_dependencies planning (entry.terms @ tests) in dependencies, types, entry.equations)
      normalisation in
  {node with state = Selected; dependencies; equations; normalisation;
    problems = normalisation_problems @ type_problems planning name types @ problems}

(* Preserve ordinary dependency discovery for inadmissible source
   declarations, so their actual failing dependencies are traced. *)
let declared_node planning name (node : symbol) actual symbol =
  let {State.world; environment; _} = planning.State.request in
  let {State.normaliser; _} = planning.State.source in
  let projection = if World.leq (term_support actual) world then
      Source_normalisation.default_projection (Lazy.force normaliser) actual else Ok None in
  match projection with
   | Error problems -> {node with state = Failed; problems}
   | Ok (Some receipt) ->
       let selected = Source_normalisation.entry receipt in
       let entry = Code_registry.find environment.code symbol in
       let tests = Option.fold ~none:[] ~some:(fun entry -> literal_tests planning entry actual) entry in
       let dependencies, types = term_dependencies planning (selected.terms @ tests) in
       let problems = match entry with
         | None -> []
         | Some entry -> match requirements planning entry with
             | Ok () -> []
             | Error missing -> [error planning name Problem.Capability ("profile lacks " ^ String.concat ", " missing)] in
       {node with state = Selected; dependencies; equations = selected.equations;
         normalisation = Some receipt; problems = type_problems planning name types @ problems}
   | Ok None -> match Code_registry.find planning.State.request.environment.code symbol with
   | None -> undeclared_node planning name node actual symbol
   | Some entry -> registered_node planning name node actual entry

(* Discovery reaches only applications and constants. *)
let[@warning "-4"] presented planning name (node : symbol) actual =
  let {State.signature; world; implementations; theory; _} = planning.State.request in
  let {State.constructors; _} = planning.State.source in
  match actual with
  | Application _ -> specialised_node planning node actual
  | _ -> match Equation_bundle.resolve signature implementations actual with
  | Error problems -> {node with state = Failed; problems}
  | Ok (Some selected) -> implementation_node planning name node actual selected
  | Ok None -> match actual with
  | Constant (symbol, _) when Symbols.mem symbol constructors || presents_quotient planning actual ->
      {node with state = Selected; constructor = true;
        problems = if World.leq (term_support actual) world then [] else [grade_problem planning name (term_support actual)]}
  | Constant _ when Option.is_some (Source_codata.observation theory actual) -> observation_node planning name node actual
  | Constant _ when Option.is_some (Source_corecursion.find theory actual) -> corecursion_node planning name node actual
  | Constant (symbol, _) -> declared_node planning name node actual symbol
  | _ -> Internal_error.violated "a planned constant is a constant"

let discover planning path actual =
  let {State.control; max_symbols; _} = planning.State.request in
  let {State.specialisations; nodes; count; dependency_problems; _} = planning.State.graph in
  Search_control.poll control;
  match Terms.find_opt actual !nodes with
  | Some _ -> []
  | None ->
      let name = constant_name actual in
      if !count >= max_symbols then Search_control.exceeded "export symbol limit exceeded";
      incr count;
      (* Retaining full dependency paths has a real cost, even when graph
         traversal itself is iterative. Charge it to the request budget. *)
      List.iter (fun _ -> Search_control.step control) path;
      let path = path @ [name] in
      (* Only a receipt with a view is a specialisation of this node. *)
      let[@warning "-4"] specialisation = match Terms.find_opt actual !specialisations with
        | Some (Ok receipt) when Option.is_some (Source_specialisation.view receipt) -> Some receipt
        | _ -> None in
      let node = {constant = actual; state = Discovered; dependencies = []; path; equations = []; implementation = None; normalisation = None; specialisation;
                  documentation = documentation planning name; context = declaration_context planning actual; problems = []; constructor = false;
                  generic = None} in
      nodes := Terms.add actual node !nodes; emit planning node;
      dependency_problems := [];
      let node = presented planning name node actual in
      let node = {node with problems = List.sort_uniq (fun a b ->
          Stdlib.compare (a.Problem.code, a.message) (b.Problem.code, b.message))
          (type_problems planning name [type_of actual] @ List.rev !dependency_problems @ node.problems)} in
      let node = {node with generic = generic_form planning node} in
      nodes := Terms.add actual node !nodes; emit planning node;
      List.map (fun dependency -> path, dependency) (node.dependencies @ Option.to_list node.generic)

let rec discover_all planning = function
  | [] -> ()
  | (path, actual) :: rest -> discover_all planning (List.rev_append (List.rev (discover planning path actual)) rest)

(* Only a function type has a result to descend into. *)
let[@warning "-4"] rec result_type = function
  | Type_application (symbol, [_; result], _) when symbol_equal symbol Syntax.function_symbol -> result_type result
  | ty -> ty

(* A whole-theory root stands for every value the named theory declares
   itself, except constructors, propositions and the internal constants of a
   package's construction, which are never entry points. Constants are taken
   directly, so private declarations count. *)
let theory_roots planning written =
  let {State.control; contexts; theory; signature; _} = planning.State.request in
  let {State.constructors; _} = planning.State.source in
  let {State.root_problems; _} = planning.State.graph in
  let name = String.sub written 0 (String.length written - 2) in
  match List.find_opt (fun context -> Theory_name.to_string (Theory.name context) = name) (theory :: contexts) with
  | None -> root_problems := Problem.make Problem.Root ("unknown theory " ^ name ^ " in the whole-theory root " ^ written) :: !root_problems; []
  | Some context ->
      List.filter_map (fun (entity : Documentation.entity) ->
          Search_control.poll control;
          let name = Ident.to_string entity.name in
          (* Only a constant with a computational result is exported. *)
          match[@warning "-4"] entity.kind, constant_type signature name with
          | Constant, ty when not (type_equal (result_type ty) prop_type || Generated_name.is_internal name) ->
              let actual = make_constant signature (name, []) in
              (match actual with
               | Constant (symbol, _) when Symbols.mem symbol constructors || presents_quotient planning actual -> None
               | _ -> discover_all planning [[], actual]; Some (actual, None))
          | _ | exception Refusal.Refused _ -> None) (Theory.declared context)

(* A typed root is its declaration at an exact instance, applied to the
   dictionaries of the declaration's class constraints there, if any, which
   the root is then specialised at. *)
let typed_root planning written =
  let {State.control; theory; _} = planning.State.request in
  let {State.specialiser; _} = planning.State.source in
  let {State.specialisations; root_problems; _} = planning.State.graph in
  let selected = Result.bind (Constant_selector.resolve ~control ~source_code:Problem.Root
      ~instance_code:Problem.RootInstance theory written) (fun selector ->
      let actual = Constant_selector.constant selector in
      (* Only a dictionary application is specialised. *)
      match[@warning "-4"] actual with
      | Constant _ -> Ok actual
      | _ -> Result.map (fun receipt -> specialisations := Terms.add actual (Ok receipt) !specialisations; actual)
               (Source_specialisation.specialise (Lazy.force specialiser) actual)) in
  match selected with
  | Error errors -> root_problems := List.rev_append errors !root_problems; None
  | Ok actual -> discover_all planning [[], actual]; Some (actual, None)

let named_root planning written =
  let {State.theory; signature; _} = planning.State.request in
  let {State.specialiser; _} = planning.State.source in
  let {State.specialisations; root_problems; _} = planning.State.graph in
  let canonical = try Ok (Namespace.resolve (Theory.scope theory) ~exists:(fun name ->
      Option.is_some (constant_type_opt signature name)) (Ident.of_string written))
    with Refusal.Refused {reason = message; _} -> Error message in
  match canonical with
  | Error message -> root_problems := Problem.make Problem.Root message :: !root_problems; None
  | Ok None ->
      let aliases = (Theory.syntax theory).aliases in
      let view = try Ok (Namespace.resolve (Theory.scope theory) ~exists:(fun name -> Term_alias.mem name aliases)
          (Ident.of_string written)) with Refusal.Refused {reason = message; _} -> Error message in
      (match view with
       | Error message -> root_problems := Problem.make Problem.Root message :: !root_problems; None
       | Ok None -> root_problems := Problem.make Problem.Root ("unknown entry constant " ^ written ^ Theory.hidden_note theory (Ident.of_string written)) :: !root_problems; None
       | Ok (Some name) ->
           (match Source_specialisation.specialise_view (Lazy.force specialiser) (Ident.to_string name) with
            | Error errors -> root_problems := List.rev_append errors !root_problems; None
            | Ok receipt ->
                let actual = Source_specialisation.call receipt in
                specialisations := Terms.add actual (Ok receipt) !specialisations;
                discover_all planning [[], actual]; Some (actual, Some (Ident.to_string name))))
  | Ok (Some name) ->
      let actual = make_constant signature (Ident.to_string name, []) in
      discover_all planning [[], actual]; Some (actual, None)

(* A written root that selects nothing is refused with its own
   diagnostics, which never describe any other root. *)
let select planning written =
  if String.ends_with ~suffix:".*" written then theory_roots planning written else Option.to_list @@
  if String.contains written ':' then typed_root planning written else named_root planning written

(* Every local failure propagates through the entire graph, including
   recursive components. No dependent is misreported as an original failure. *)
let propagate_failures planning =
  let {State.control; _} = planning.State.request in
  let {State.nodes; _} = planning.State.graph in
  nodes := Terms.map (fun (node : symbol) -> {node with state = if List.is_empty node.problems then Admitted else Failed}) !nodes;
  let callers = ref Terms.empty and failures = Queue.create () in
  Terms.iter (fun actual (node : symbol) ->
      Search_control.step control;
      if node.state = Failed then Queue.add actual failures;
      List.iter (fun dependency ->
          Search_control.step control;
          callers := Terms.add dependency (actual :: Option.value ~default:[] (Terms.find_opt dependency !callers)) !callers)
        node.dependencies) !nodes;
  while not (Queue.is_empty failures) do
    Search_control.step control;
    let failure = Queue.take failures in
    List.iter (fun actual ->
        Search_control.step control;
        let node = Terms.find actual !nodes in
        if node.state = Admitted then begin
          let cause = Terms.find failure !nodes in
          let related = List.filter_map (fun problem -> Option.map (fun source -> source, "dependency: " ^ problem.Problem.message) problem.primary) cause.problems in
          let problem = Problem.make ?primary:(primary planning (constant_name actual)) ~related Problem.Dependency
              ("blocked by dependency " ^ constant_name failure ^ " : " ^ show_type (type_of failure)) in
          nodes := Terms.add actual {node with state = Blocked; problems = [problem]} !nodes;
          Queue.add actual failures
        end) (Option.value ~default:[] (Terms.find_opt failure !callers))
  done

(* A generic constant planned only for its instances is kept when it was
   admitted, together with what it calls. *)
let rec close nodes reached = function
  | [] -> reached
  | actual :: pending when Terms.mem actual reached -> close nodes reached pending
  | actual :: pending -> match Terms.find_opt actual !nodes with
    | None -> close nodes reached pending
    | Some node ->
        let generic = List.filter (fun generic -> match Terms.find_opt generic !nodes with
            | Some (shared : symbol) -> shared.state = Admitted | None -> false) (Option.to_list node.generic) in
        close nodes (Terms.add actual () reached) (node.dependencies @ generic @ pending)

let plan ~control ~on_event ~world ~max_symbols ~implementations ?inputs ~mappings ~operations
    ~registry ~(profile : Compatibility.t) ~contexts theory written_roots =
  let planning = create ~control ~on_event ~world ~max_symbols ~implementations ?inputs ~mappings ~operations
      ~registry ~profile ~contexts theory in
  let {State.operations; _} = planning.State.source in
  let {State.instantiated; nodes; plan_problems; root_problems; unresolved; _} = planning.State.graph in
  let selected_roots = List.concat_map (fun written ->
      Search_control.poll control;
      root_problems := [];
      let selected = select planning written in
      if not (List.is_empty !root_problems) then unresolved := (written, List.rev !root_problems) :: !unresolved;
      selected) written_roots in
  let selected_roots = List.fold_left (fun selected (actual, view) ->
      if List.exists (fun (other, _) -> term_equal other actual) selected then selected else (actual, view) :: selected)
      [] selected_roots |> List.rev in
  let roots, root_views = List.split selected_roots in
  if List.is_empty written_roots then plan_problems := Problem.make Problem.Roots "at least one entry constant is required" :: !plan_problems;
  propagate_failures planning;
  let kept = close nodes Terms.empty roots in
  let symbols = List.filter (fun (node : symbol) -> Terms.mem node.constant kept) (List.map snd (Terms.bindings !nodes)) in
  List.iter (emit planning) symbols;
  {profile; roots; root_views; symbols; contexts; inputs; mappings = !instantiated; operations; implementations; problems = List.rev !plan_problems;
   unresolved = List.rev !unresolved}

let build ?control ?(on_event = fun _ -> ()) ?(world = World.intuitionistic) ?(max_symbols = 100_000)
    ?(implementations = Equation_bundle.empty) ?inputs
    ?(mappings = Mapping.empty) ?(operations = Functional_operation.empty ())
    ~registry ~profile ~contexts theory written_roots =
  if max_symbols < 1 then invalid_arg "export max_symbols must be positive";
  let control = Search_control.resolve control in
  let profile = match Backend.profile registry profile with Some profile -> profile | None -> invalid_arg ("unknown compatibility profile " ^ profile) in
  (* An exhausted budget ends planning with a diagnosis naming the requested
     roots; cancellation and every other control exception still propagate. *)
  try plan ~control ~on_event ~world ~max_symbols ~implementations ?inputs ~mappings ~operations
        ~registry ~profile ~contexts theory written_roots
  with exn when Option.is_some (Control_exception.exhaustion exn) ->
    {profile; roots = []; root_views = []; symbols = []; contexts; mappings; operations; inputs; implementations;
     problems = [Problem.resource_limit ~roots:written_roots exn]; unresolved = []}

let restrict plan keep =
  let roots, root_views = List.split (List.filter (fun (root, _) -> keep root) (List.combine plan.roots plan.root_views)) in
  let index = List.fold_left (fun index (symbol : symbol) -> Terms.add symbol.constant symbol index) Terms.empty plan.symbols in
  let rec close reached = function
    | [] -> reached
    | constant :: pending when Terms.mem constant reached -> close reached pending
    | constant :: pending -> match Terms.find_opt constant index with
      | None -> close reached pending
      | Some symbol -> close (Terms.add constant () reached)
                         (List.rev_append (Option.to_list symbol.generic) (List.rev_append symbol.dependencies pending)) in
  let reached = close Terms.empty roots in
  {plan with roots; root_views; unresolved = []; symbols = List.filter (fun (symbol : symbol) -> Terms.mem symbol.constant reached) plan.symbols}

(* The symbols the roots reach through planned dependencies alone; the
   others were planned only as the generic constants of type instances. *)
let required (plan : t) =
  let index = List.fold_left (fun index (symbol : symbol) -> Terms.add symbol.constant symbol index) Terms.empty plan.symbols in
  let rec close reached = function
    | [] -> reached
    | constant :: pending when Terms.mem constant reached -> close reached pending
    | constant :: pending -> match Terms.find_opt constant index with
      | None -> close reached pending
      | Some symbol -> close (Terms.add constant () reached) (List.rev_append symbol.dependencies pending) in
  close Terms.empty plan.roots

let json plan =
  let show term = show_type (type_of term) in
  let root_reference root view =
    (* Only an object reference has room for a view. *)
    match[@warning "-4"] view, reference root with
    | Some name, J.Object fields -> J.Object (("view", J.String name) :: fields)
    | _, value -> value in
  J.Object ["schema", J.integer 1; "backend", J.String plan.profile.backend; "profile", J.String plan.profile.id;
    "semanticModel", Option.fold ~none:J.Null ~some:(fun s -> J.String s) plan.profile.semantic_model;
    "certified", J.Bool false; "successful", J.Bool (successful plan);
    "minimumCompiler", J.String (Compatibility.version_string plan.profile.minimum);
    "edition", Option.fold ~none:J.Null ~some:(fun s -> J.String s) plan.profile.edition;
    "inputs", Option.fold ~none:J.Null ~some:Source_inventory.json plan.inputs;
    "mappings", Mapping.json plan.mappings;
    "roots", J.Array (List.map2 root_reference plan.roots plan.root_views);
    "problems", J.Array (List.map Problem.json plan.problems);
    "unresolved", J.Array (List.map (fun (written, problems) -> J.Object ["root", J.String written;
      "problems", J.Array (List.map Problem.json problems)]) plan.unresolved);
    "symbols", J.Array (List.map (fun node -> J.Object ["constant", J.String (constant_name node.constant);
      "type", J.String (show node.constant); "state", J.String (state_name node.state);
      "constructor", J.Bool node.constructor; "documented", J.Bool (Option.is_some node.documentation);
      "context", Option.fold ~none:J.Null ~some:(fun context -> J.String (Theory_name.to_string (Theory.name context))) node.context;
      "implementation", implementation_json node.implementation; "equationGroups", J.integer (List.length node.equations);
      "normalisation", Option.fold ~none:J.Null ~some:Source_normalisation.json node.normalisation;
      "view", Option.fold ~none:J.Null ~some:(fun receipt ->
          Option.fold ~none:J.Null ~some:(fun name -> J.String name) (Source_specialisation.view receipt)) node.specialisation;
      "path", J.Array (List.map (fun s -> J.String s) node.path);
      "dependencies", J.Array (List.map reference node.dependencies);
      "problems", J.Array (List.map Problem.json node.problems)]) plan.symbols)]

let text plan =
  let lines = List.map (fun node ->
      state_name node.state ^ " " ^ constant_name node.constant ^
      Option.fold ~none:"" ~some:(fun (bundle, (origin : Equation_bundle.origin)) ->
          " [code bundle " ^ bundle ^ "; " ^ origin.label ^ "]") node.implementation ^
      Option.fold ~none:"" ~some:(fun receipt -> " [" ^ Source_normalisation.label receipt ^ "]") node.normalisation ^ "\n" ^
      String.concat "" (List.map (fun problem -> "  " ^ Problem.text problem ^ "\n") node.problems)) plan.symbols in
  Printf.sprintf "Export plan %s (%s): %d constants; source certification not performed\n%s%s"
    plan.profile.id plan.profile.backend (List.length plan.symbols)
    (String.concat "\n" (List.map Problem.text (problems plan))) (String.concat "" lines)

let functional_selection (plan : t) =
  let required = required plan in
  let symbols = List.map (fun (node : symbol) ->
      let admission = match node.state with
        | Admitted -> Functional_program.Admitted
        | Blocked -> Functional_program.Dependency_failed
        | Discovered | Selected | Failed -> Functional_program.Rejected in
      Functional_program.symbol ~shared:(not (Terms.mem node.constant required)) ?implementation:node.implementation ?normalisation:node.normalisation ?specialisation:node.specialisation ?documentation:node.documentation ?context:node.context
        ~admission ~constructor:node.constructor ~equations:node.equations ~problems:node.problems node.constant) plan.symbols in
  Functional_program.request_with_contexts ~contexts:plan.contexts ~roots:plan.roots ~symbols ~problems:(problems plan)
  |> Functional_program.with_original_selection ~implementations:plan.implementations
  |> Functional_program.with_mappings plan.mappings
  |> Functional_program.with_operations plan.operations
