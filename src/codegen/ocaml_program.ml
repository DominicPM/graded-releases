[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Ocaml_ir

let policy = Ocaml_backend.policy

type t = {
  context : Native_lowering.t;
  files : string list;
  units : string Native_names.t;
  multiple : bool;
  destinations : Layout.destination list;
  mutable values : Names.t;
  mutable types : Names.t;
  mutable constructors : Names.t;
}

type namespace = Values | Types | Constructors

let create context runtime =
  let control = control context and input = input context in
  let runtime_values = List.fold_left (fun found (definition : Functional_program.definition) ->
      Terms.add definition.code.source () found) Terms.empty (runtime_order runtime) in
  let files = List.filter_map (fun (binding : Layout.binding) ->
      if Terms.mem binding.constant runtime_values then Some binding.destination.file else None) input.values @
    List.map (fun (binding : Functional_native.codata_binding) -> binding.destination.file) input.codata @
    List.filter_map (fun (group : Datatype_layout.group) ->
        if runtime_group runtime group then Some group.binding.destination.file else None)
      (Datatype_layout.groups (datatype_layout context))
    |> List.sort_uniq String.compare in
  let units = List.fold_left (fun units file ->
      Search_control.step control;
      if not (Layout.portable_path file && policy.file file) then
        refuse Problem.FunctionalLayout ("invalid OCaml functional output path " ^ file);
      let name = unit_name file in
      if Native_names.mem (String.lowercase_ascii name) units then
        refuse Problem.BuildUnits ("OCaml compilation unit " ^ name ^ " is assigned to both " ^
          Native_names.find (String.lowercase_ascii name) units ^ " and " ^ file);
      Native_names.add (String.lowercase_ascii name) file units) Native_names.empty files in
  let destinations = List.map (fun (binding : Layout.binding) -> binding.destination) input.values @
    List.map (fun (binding : Functional_native.datatype_binding) -> binding.destination) input.datatypes in
  {context; files; units; multiple = List.length files > 1; destinations;
   values = Names.empty; types = Names.empty; constructors = Names.empty}

let context program = program.context
let files program = program.files
let unit_file program name = Native_names.find (String.lowercase_ascii name) program.units
let multiple program = program.multiple
let qualified program = qualified program.multiple
let module_scope program = module_scope program.multiple

(* A dotted path of modules ending in a value or type name. *)
let rec valid_path = function
  | [] -> false
  | [name] -> policy.identifier name && not (List.mem name policy.reserved)
  | name :: rest -> policy.module_identifier name && valid_path rest

(* Whether a generated unit or module takes the first name of an external
   path. *)
let shadows program path =
  let first = Internal_error.head path in
  List.exists (fun (destination : Layout.destination) ->
      String.equal first (unit_name destination.file) || List.mem first destination.modules) program.destinations

let check_operation program (operation : Mapping.operation) =
  let control = control program.context and input = input program.context in
  Search_control.step control;
  let fail code message = raise (Refused [Problem.make ?primary:operation.contract.source code
      ("OCaml operation mapping for " ^ Mapping.operation_name operation ^ " to " ^
       String.concat "." operation.target ^ " (" ^ operation.contract.label ^ "): " ^ message)]) in
  if List.length operation.target < 2 || not (valid_path operation.target) then
    fail Problem.MappingPath "OCaml functional operations require a qualified external module/value path";
  let first = Internal_error.head operation.target in
  let rec contains (expression : Functional_ir.expression) =
    Search_control.step control;
    (match expression.node with
     | Operation (selected, _) -> term_equal (Functional_operation.source selected) operation.source
     | Local _ | Global _ | Apply _ | Lambda _ | Match _ | Represent _ | Restrict _ | Let _ | Observe _
     | Measure _ | Present _ | Construct _ | Erased _ -> false) || List.exists contains (Functional_ir.children expression) in
  let destination = Layout.destinations input.values in
  let callers = match destination operation.source with
    | Some caller -> [caller]
    | None -> List.filter_map (fun (definition : Functional_program.definition) ->
        if contains definition.code.body then destination definition.code.source else None)
        input.source.order in
  let rec prefixes prefix = function
    | [] -> [prefix]
    | name :: rest -> prefix :: prefixes (prefix @ [name]) rest in
  List.iter (fun (caller : Layout.destination) ->
      let scopes = prefixes [] caller.modules in
      let shadow = List.find_opt (fun (destination : Layout.destination) ->
          String.equal first (unit_name destination.file) || destination.file = caller.file &&
          List.exists (fun scope -> List.mem (scope @ [first]) (prefixes [] destination.modules)) scopes)
          program.destinations in
      Option.iter (fun (destination : Layout.destination) -> fail Problem.MappingNamespace
          ("external OCaml module " ^ first ^ " is shadowed for " ^ qualified program caller ^
           " by generated placement in " ^ destination.file ^ "; choose an unshadowed external path or another placement"))
        shadow) callers

let check_representation program (conversion : Mapping.representation) =
  let fail message = raise (Refused [Problem.make ?primary:conversion.contract.source Problem.MappingPath
      (conversion.contract.label ^ ": " ^ message)]) in
  let codecs = Option.fold ~none:[] ~some:(fun (codecs : Mapping.codecs) -> [codecs.to_native; codecs.from_native])
      conversion.codecs in
  List.iter (fun path -> if not (valid_path path) then fail "invalid OCaml representation type or conversion path")
    (conversion.target :: codecs);
  List.iter (fun path -> if List.length path < 2 then fail "conversion functions require qualified external paths";
      if shadows program path then
        raise (Refused [Problem.make ?primary:conversion.contract.source Problem.MappingNamespace
            (conversion.contract.label ^ ": generated placement would shadow an external conversion module")]))
    (codecs @ (if List.length conversion.target > 1 then [conversion.target] else []))

let check_model program (model : Natural_model.t) =
  let fail code message = raise (Refused [Problem.make ?primary:model.contract.source code
      (model.contract.label ^ ": " ^ message)]) in
  List.iter (fun path ->
      if List.length path < 2 || not (valid_path path) then
        fail Problem.MappingPath "natural model paths must be qualified OCaml identifiers";
      if shadows program path then
        fail Problem.MappingNamespace "generated placement would shadow the natural model module")
    (model.target_type :: List.map snd model.operations)

let check_paths program ~models =
  let input = input program.context in
  List.iter (check_operation program) (Mapping.operations input.mappings);
  List.iter (check_representation program) (Mapping.representations input.mappings);
  List.iter (check_model program) models

let codata_path program (view : Codata_external.t) path =
  let contract = Codata_external.contract view in
  let fail code message = raise (Refused [Problem.make ?primary:contract.source code
      (contract.label ^ ": " ^ message)]) in
  if List.length path < 2 || not (valid_path path) then
    fail Problem.MappingPath "codata target requires a qualified external OCaml path";
  if shadows program path then
    fail Problem.MappingNamespace "a generated placement shadows the codata external module";
  path

let location program namespace (destination : Layout.destination) =
  Search_control.step (control program.context);
  if String.length destination.name > 200 || List.length destination.modules > 64
     || String.length destination.file > 1024 then
    refuse Problem.FunctionalLayout "OCaml name, module nesting or source path exceeds the layout limit";
  let valid = match namespace with
    | Constructors -> policy.module_identifier
    | Values | Types -> policy.identifier in
  if not (valid destination.name) || List.mem destination.name Ocaml_backend.reserved then
    refuse Problem.FunctionalName ("invalid OCaml name " ^ destination.name);
  if not (List.for_all (fun name -> policy.module_identifier name && not (List.mem name Ocaml_backend.reserved))
            destination.modules) then
    refuse Problem.FunctionalName "invalid OCaml module path";
  if not (Layout.portable_path destination.file && policy.file destination.file) then
    refuse Problem.FunctionalLayout "invalid OCaml functional output path";
  if destination.visibility = Layout.Crate then refuse Problem.Visibility "OCaml has no crate visibility"

let place program namespace destination =
  location program namespace destination;
  let name = qualified program destination in
  let names = match namespace with
    | Values -> program.values
    | Types -> program.types
    | Constructors -> program.constructors in
  if Names.mem name names then refuse Problem.FunctionalName ("duplicate OCaml name " ^ name);
  let names = Names.add name names in
  match namespace with
  | Values -> program.values <- names
  | Types -> program.types <- names
  | Constructors -> program.constructors <- names

let place_items program ~shared_instances =
  let context = program.context in
  let input = input context in
  let values = List.fold_left (fun found (binding : Layout.binding) ->
      place program Values binding.destination;
      if Terms.mem binding.constant found then refuse Problem.FunctionalLayout "a functional declaration has multiple placements";
      Terms.add binding.constant binding.destination found) Terms.empty input.values in
  let values = List.fold_left (fun found (instance, generic) -> match Terms.find_opt generic found with
      | Some destination -> Terms.add instance destination found
      | None -> found) values shared_instances in
  List.iter (fun (group : Datatype_layout.group) -> place program Types group.binding.destination)
    (Datatype_layout.groups (datatype_layout context));
  List.iter (fun (binding : Functional_native.codata_binding) ->
      List.iter (place program Types) [binding.destination; binding.layer]) input.codata;
  values
