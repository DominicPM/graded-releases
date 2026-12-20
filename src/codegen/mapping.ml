[@@@warning "+4"]

open Graded
open Kernel
type contract = External_contract.t = {label : string; statement : string; source : Source.range option}
type operation_kind = Function | Constant
type role = Implementation | Oracle
type operation = {source : term; target : string list; kind : operation_kind; role : role; arity : int; contract : contract}
type codecs = {to_native : string list; from_native : string list; constant_safe : bool}
type numerals = {decimal : string list; of_decimal : string list}
type representation = {source_type : simple_type; target : string list; codecs : codecs option;
                       numerals : numerals option; contract : contract}
module Terms = Map.Make (struct type t = term let compare = term_compare end)
module Types = Map.Make (struct type t = simple_type let compare = type_compare end)
type t = {operations : Mapping_entry.t Terms.t; representations : Mapping_entry.t Types.t;
          presentations : Mapping_entry.t Types.t; families : Mapping_entry.family list}
let empty = {operations = Terms.empty; representations = Types.empty; presentations = Types.empty; families = []}
let obligation (contract : contract) = contract.label ^ ": " ^ contract.statement
let problems = External_contract.problems
let oracle_declared theory source = match fst (Syntax.strip_applications source) with
  | Constant (symbol, _) ->
      (match Code_registry.find (Theory.environment theory).Environment.code symbol with
       | Some entry -> entry.oracle
       | None -> false)
  | Variable _ | Application _ | Abstraction _ -> false
let external_operation ?(role = Implementation) signature ~source ~target ~kind ~contract =
  let errors = problems contract [target] in
  (* A class-generic constant is mapped at an instance as the constant
     applied to that instance's closed dictionaries, as a selector at a type
     writes it. *)
  let head, prefix = Syntax.strip_applications source in
  let constant = match head with Constant _ -> true | Variable _ | Application _ | Abstraction _ -> false in
  let closed argument = List.is_empty (free_variables argument) in
  let errors = if Signature.admits_term signature source && constant && List.for_all closed prefix then errors else
      Problem.make ?primary:contract.source Problem.Mapping
        "operation mapping requires an actual source constant in this signature, applied to nothing but closed dictionaries" :: errors in
  let rec arity count = function
    | Type_application (symbol, [_; result], _) when symbol_equal symbol Syntax.function_symbol -> arity (count + 1) result
    | Type_variable _ | Type_application _ -> count in
  let arity = arity 0 (type_of source) in
  let errors = if kind = Constant && arity <> 0 then
      Problem.make ?primary:contract.source Problem.Mapping "a native constant mapping requires a nullary source value" :: errors else errors in
  if List.is_empty errors then Ok {source; target; kind; role; arity; contract} else Error errors
let operation_name (operation : operation) = fst (Syntax.destruct_constant (fst (Syntax.strip_applications operation.source)))
let external_representation ?codecs ?numerals signature ~source_type ~target ~contract =
  let errors = problems contract (target :: Option.fold ~none:[] ~some:(fun codecs -> [codecs.to_native; codecs.from_native]) codecs
                                  @ Option.fold ~none:[] ~some:(fun numerals -> [numerals.decimal; numerals.of_decimal]) numerals) in
  let errors = if Signature.admits_type signature source_type then errors else
      Problem.make ?primary:contract.source Problem.Mapping "representation belongs to a foreign source signature" :: errors in
  if List.is_empty errors then Ok {source_type; target; codecs; numerals; contract} else Error errors
let external_operation_provider = Mapping_entry.provider ~name:"external-operation"
    ~subject:(fun (operation:operation) -> Mapping_entry.Operation operation.source)
    ~validate:(fun context (operation:operation) ->
      match external_operation ~role:operation.role (Theory.signature context.Mapping_entry.theory) ~source:operation.source
          ~target:operation.target ~kind:operation.kind ~contract:operation.contract with
      | Ok _ when operation.role = Oracle && not (oracle_declared context.Mapping_entry.theory operation.source) ->
          Error [Problem.make ?primary:operation.contract.source Problem.MappingOracle
                   "an oracle mapping replaces only a constant declared with [oracle]"]
      | Ok checked when checked.arity=operation.arity -> Ok ()
      | Ok _ -> Error [Problem.make ?primary:operation.contract.source Problem.Mapping "external operation arity changed"]
      | Error problems -> Error problems)
    ~evidence:(fun _ -> []) ~protection:(fun _ -> {Mapping_entry.types=[];terms=[]})
let external_representation_provider = Mapping_entry.provider ~name:"external-representation"
    ~subject:(fun (representation:representation) -> Mapping_entry.Representation representation.source_type)
    ~validate:(fun context (representation:representation) ->
      match external_representation (Theory.signature context.Mapping_entry.theory)
          ~source_type:representation.source_type ~target:representation.target
          ?codecs:representation.codecs ?numerals:representation.numerals ~contract:representation.contract with
      | Ok _ -> Ok () | Error problems -> Error problems)
    ~evidence:(fun _ -> []) ~protection:(fun _ -> {Mapping_entry.types=[];terms=[]})
let is_external_entry entry = Option.is_some (Mapping_entry.project external_operation_provider entry)
  || Option.is_some (Mapping_entry.project external_representation_provider entry)
let operation_entry mappings source = Terms.find_opt source mappings.operations
let representation_entry mappings source = Types.find_opt source mappings.representations
let operation mappings source = Option.bind (operation_entry mappings source) (Mapping_entry.project external_operation_provider)
let representation mappings source = Option.bind (representation_entry mappings source) (Mapping_entry.project external_representation_provider)
let presentation_entries mappings = List.map snd (Types.bindings mappings.presentations)
let entries mappings = List.map snd (Terms.bindings mappings.operations) @ List.map snd (Types.bindings mappings.representations)
  @ presentation_entries mappings
let operations mappings = List.filter_map (Mapping_entry.project external_operation_provider) (entries mappings)
let representations mappings = List.filter_map (Mapping_entry.project external_representation_provider) (entries mappings)
let contract entry = match Mapping_entry.project external_operation_provider entry with
  | Some operation -> Some operation.contract
  | None -> (match Mapping_entry.project external_representation_provider entry with
      | Some representation -> Some representation.contract
      | None -> Option.map Codata_external.contract (Codata_external.project entry))
let external_contract = contract
let label entry = match contract entry with Some contract -> contract.label | None -> Mapping_entry.provider_name entry
let site entry = match contract entry with Some contract -> contract.source | None ->
  let origins = Mapping_entry.origins entry in
  (match origins.selection with Some _ as source -> source | None -> origins.declaration)
let family_site family =
  let origins = Mapping_entry.family_origins family in
  match origins.selection with Some _ as source -> source | None -> origins.declaration
let add_families mappings families =
  let errors = ref [] in
  let index = List.fold_left (fun index family ->
      Types.add (Mapping_entry.family_pattern family) family index) Types.empty mappings.families in
  let _, added = List.fold_left (fun (index, added) family ->
      let pattern = Mapping_entry.family_pattern family in
      (match Types.find_opt pattern index with
       | Some previous -> errors := Problem.make ?primary:(family_site family)
           ~related:(Option.to_list (Option.map (fun source -> source, "previous family: " ^ Mapping_entry.family_label previous)
               (family_site previous)))
           Problem.MappingConflict ("more than one mapping family addresses the same source type: "
               ^ Mapping_entry.family_label family) :: !errors
       | None -> ());
      let index = if Types.mem pattern index then index else Types.add pattern family index in
      index, family :: added) (index, []) families in
  let families = mappings.families @ List.rev added in
  if List.is_empty !errors then Ok {mappings with families} else Error (List.rev !errors)
let make_entries ?control entries =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  let errors = ref [] in
  let duplicate previous entry = errors := Problem.make ?primary:(site entry)
      ~related:(Option.to_list (Option.map (fun source -> source, "previous mapping: " ^ label previous) (site previous)))
      Problem.MappingConflict ("more than one native mapping addresses the same source instance: " ^ label entry) :: !errors in
  let mappings = List.fold_left (fun mappings entry ->
    Mapping_entry.check_bounds ~control entry;
    match Mapping_entry.subject entry with
    | Mapping_entry.Operation source ->
        Option.iter (fun previous -> duplicate previous entry) (operation_entry mappings source);
        {mappings with operations=Terms.add source entry mappings.operations}
    | Mapping_entry.Representation source ->
        Option.iter (fun previous -> duplicate previous entry) (representation_entry mappings source);
        {mappings with representations=Types.add source entry mappings.representations}
    | Mapping_entry.Presentation pattern ->
        Option.iter (fun previous -> duplicate previous entry) (Types.find_opt pattern mappings.presentations);
        {mappings with presentations=Types.add pattern entry mappings.presentations}) empty entries in
  if List.is_empty !errors then Ok mappings else Error (List.rev !errors)
let make ~operations ~representations =
  make_entries (List.map (Mapping_entry.pack external_operation_provider) operations
    @ List.map (Mapping_entry.pack external_representation_provider) representations)
let merge ?control mappings =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let reversed = List.fold_left (fun found mappings ->
      Search_control.step control;
      let add _ entry found = Search_control.step control; entry :: found in
      let found = Terms.fold add mappings.operations found in
      let found = Types.fold add mappings.representations found in
      Types.fold add mappings.presentations found) [] mappings in
  let ordered = List.fold_left (fun found entry -> Search_control.step control; entry :: found) [] reversed in
  Result.bind (make_entries ~control ordered) (fun merged ->
      add_families merged (List.concat_map (fun mappings -> mappings.families) mappings))
let make_families families = add_families empty families
let families mappings = mappings.families
let instantiate context ~contexts mappings ty =
  Search_control.observe context.Mapping_entry.control @@ fun () ->
  Search_control.step context.control;
  if Option.is_some (representation_entry mappings ty) || List.is_empty mappings.families then Ok mappings else
  let matches family = Search_control.step context.control; Mapping_entry.matches family ty in
  (* An instance that is not ground has no static width, so no family view:
     it keeps whatever presentation its type has without one. *)
  if type_variables ty <> [] then Ok mappings
  else
    match List.filter matches mappings.families with
    | [] -> Ok mappings
    | [family] ->
        Result.map (fun entry -> {mappings with representations = Types.add ty entry mappings.representations})
          (Mapping_entry.instantiate_family context ~contexts family ty)
    | family :: others -> Error [Problem.make ?primary:(family_site family)
        ~related:(List.filter_map (fun other -> Option.map (fun source -> source, "also covered by " ^ Mapping_entry.family_label other)
            (family_site other)) others)
        Problem.MappingConflict ("more than one mapping family covers the same source instance: " ^ Mapping_entry.family_label family)]
type measure = {dictionary : term; value : term; label : string; site : Source.range option}
let measures mappings = List.filter_map (fun family -> Option.map (fun (dictionary, value) ->
    {dictionary; value; label = Mapping_entry.family_label family; site = family_site family})
    (Mapping_entry.family_measure family)) mappings.families
let measured_dictionary mappings ty =
  let instance measure = Option.is_some (Syntax.type_match_opt (type_of measure.dictionary) ty []) in
  match List.filter instance (measures mappings) with
  | [measure] -> Some measure
  | _ -> None
let measured mappings term =
  let at measure =
    let types = ref [] and dictionary = ref None in
    let rec walk pattern actual = match pattern, actual with
      | Kernel.Variable _, _ when term_equal pattern measure.dictionary ->
          types := Syntax.type_match (type_of pattern) (type_of actual) !types;
          (match !dictionary with
           | None -> dictionary := Some actual
           | Some known -> if not (term_equal known actual) then raise Exit)
      | Kernel.Constant (expected, pattern_type), Kernel.Constant (found, actual_type) when expected.name = found.name ->
          types := Syntax.type_match pattern_type actual_type !types
      | Kernel.Application (f, x, _), Kernel.Application (f', x', _) -> walk f f'; walk x x'
      | (Kernel.Variable _ | Kernel.Constant _ | Kernel.Application _ | Kernel.Abstraction _), _ -> raise Exit in
    match walk measure.value term; !dictionary with
    | exception (Exit | Kernel.Refused _ | Refusal.Refused _) -> None
    | None -> None
    | Some found ->
        let rebuilt = substitute [found, to_variable (Kernel.instantiate !types measure.dictionary)] (Kernel.instantiate !types measure.value) in
        if term_equal rebuilt term then Some (measure, found) else None in
  (* The dictionary's type must have this measure alone. *)
  match List.find_map at (measures mappings) with
  | Some (measure, found) as recognised when (match measured_dictionary mappings (type_of found) with
      | Some only -> term_equal only.dictionary measure.dictionary && term_equal only.value measure.value
      | None -> false) -> recognised
  | _ -> None
let presented_natural mappings term =
  (* Every variable the dictionary is built from is itself a dictionary that
     its natural presents, so the natural reads nothing else. *)
  let presented variable = Option.is_some (measured_dictionary mappings (type_of variable)) in
  match measured_dictionary mappings (type_of term) with
  | Some measure when not (is_variable term) && List.for_all presented (free_variables term) ->
      let types = Syntax.type_match (type_of measure.dictionary) (type_of term) [] in
      Some (substitute [term, to_variable (Kernel.instantiate types measure.dictionary)] (Kernel.instantiate types measure.value))
  | _ -> None
let instance mappings ty = List.exists (fun family -> Mapping_entry.covers family ty) mappings.families
let same_entries ?control left right =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  let same left right = Search_control.step control; left == right in
  Terms.equal same left.operations right.operations && Types.equal same left.representations right.representations
  && Types.equal same left.presentations right.presentations
  && List.equal (fun left right -> left == right) left.families right.families
let protected_types mappings = List.concat_map (fun entry -> (Mapping_entry.protection entry).types) (entries mappings)
  |> List.sort_uniq type_compare
let source_protected_types ?control mappings =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  let collect _ entry found =
    Search_control.step control;
    match Mapping_entry.project external_representation_provider entry with
    | Some _ -> found
    | None -> List.fold_left (fun found ty ->
        Search_control.step control; Types.add ty () found) found (Mapping_entry.protection entry).types in
  let protected = Terms.fold collect mappings.operations Types.empty in
  let protected = Types.fold collect mappings.representations protected in
  let protected = Types.fold collect mappings.presentations protected in
  Types.fold (fun ty () found -> Search_control.step control; ty :: found) protected []
let protected_terms mappings = List.concat_map (fun entry -> (Mapping_entry.protection entry).terms) (entries mappings)
  |> List.sort_uniq term_compare
let case_protections mappings =
  let protection entry = Mapping_entry.protection entry in
  let operations = List.map snd (Terms.bindings mappings.operations)
  and representations = List.map snd (Types.bindings mappings.representations) in
  let internal = List.filter (fun entry ->
      Option.is_none (Mapping_entry.project external_representation_provider entry)) representations in
  List.concat_map (fun entry -> (protection entry).types) (operations @ internal) |> List.sort_uniq type_compare,
  List.concat_map (fun entry -> (protection entry).terms) (operations @ representations) |> List.sort_uniq term_compare
let validate context mappings =
  Search_control.observe context.Mapping_entry.control @@ fun () ->
  Search_control.step context.control;
  let errors = List.concat_map (fun entry -> match Mapping_entry.validate context entry with
      Ok () -> [] | Error problems -> problems) (entries mappings)
    @ List.concat_map (fun family -> match Mapping_entry.validate_family context family with
      Ok () -> [] | Error problems -> problems) mappings.families in
  if errors=[] then Ok () else Error errors
let json ?control mappings =
  let control = Search_control.resolve control in
  let module J = Graded_wire.Json in
  let path names = J.Array (List.map (fun name -> J.String name) names) in
  let contract (contract : contract) = J.Object ["label", J.String contract.label; "statement", J.String contract.statement;
    "source", Option.fold ~none:J.Null ~some:Problem.location_json contract.source; "evidence", J.String "external-contract"] in
  let nodes = ref 0 in
  let rec source_type depth ty =
    Search_control.step control; incr nodes;
    if depth > 128 || !nodes > 10_000 then raise (Search_control.Resource_limit "mapping source type report exceeds its size/depth limit");
    match ty with
    | Type_variable name -> J.Object ["variable", J.String name]
    | Type_application (symbol, arguments, _) -> J.Object ["constructor", J.String symbol.name;
        "arguments", J.Array (List.map (source_type (depth + 1)) arguments)] in
  let rec source_term depth term =
    Search_control.step control; incr nodes;
    if depth>128 || !nodes>10_000 then raise (Search_control.Resource_limit "mapping source term report exceeds its size/depth limit");
    let body = match term with
      | Kernel.Constant (symbol,_) -> ["constant",J.String symbol.name]
      | Variable { var_name = name; _ } -> ["variable",J.String name]
      | Application (operator,argument,_) -> ["application",J.Array [source_term (depth+1) operator;source_term (depth+1) argument]]
      | Abstraction (variable,body,_) -> ["abstraction",J.Array [source_term (depth+1) (var_term variable);source_term (depth+1) body]] in
    J.Object (("type",source_type (depth+1) (type_of term))::body) in
  let entry_json entry =
    Search_control.step control;
    let origins = Mapping_entry.origins entry in
    let subject = match Mapping_entry.subject entry with
      | Representation ty -> J.Object ["type",source_type 0 ty]
      | Presentation ty -> J.Object ["presentation",source_type 0 ty]
      | Operation term -> J.Object ["operation",source_term 0 term] in
    J.Object ["provider",J.String (Mapping_entry.provider_name entry); "subject",subject;
      "declaration",Option.fold ~none:J.Null ~some:Problem.location_json origins.declaration;
      "selection",Option.fold ~none:J.Null ~some:Problem.location_json origins.selection;
      "witnesses",J.Array (List.map (fun (item:Mapping_entry.evidence) ->
          Search_control.step control;
          J.Object ["label",J.String item.label;"world",J.String (World_name.name (grade item.theorem));
            "axioms",J.Array (List.map (fun name -> J.String name) (Kernel.axiom_dependencies item.theorem));
            "location",Option.fold ~none:J.Null ~some:Problem.location_json item.origin]) (Mapping_entry.evidence entry));
      "metadata",Mapping_entry.metadata entry;
      "nativeModelChecked",J.Bool false; "serializedBytesChecked",J.Bool false] in
  J.Object ["entries",J.Array (List.map entry_json (entries mappings));
    "operations", J.Array (List.map (fun (operation : operation) -> J.Object [
      "source", J.String (operation_name operation);
      "dictionaries", J.Array (List.map (source_term 0) (snd (Syntax.strip_applications operation.source)));
      "sourceType", source_type 0 (type_of operation.source); "target", path operation.target;
      "kind", J.String (if operation.kind = Constant then "constant" else "function");
      "role", J.String (match operation.role with Implementation -> "implementation" | Oracle -> "oracle");
      "arity", J.integer operation.arity; "contract", contract operation.contract]) (operations mappings));
    "representations", J.Array (List.map (fun (representation : representation) -> J.Object [
      "sourceType", source_type 0 representation.source_type; "target", path representation.target;
      "codecs", Option.fold ~none:J.Null ~some:(fun codecs -> J.Object [
          "toNative", path codecs.to_native; "fromNative", path codecs.from_native;
          "constantSafe", J.Bool codecs.constant_safe]) representation.codecs;
      "contract", contract representation.contract]) (representations mappings))]
