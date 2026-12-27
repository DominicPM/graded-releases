[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Rust_ir

let policy = Rust_backend.policy

type tables = {
  values : Layout.destination Terms.t ref;
  constants : unit Terms.t ref;
  clone_requirements : Names.t Terms.t ref;
  static_requirements : Names.t Terms.t ref;
  callable_requirements : (int * callback) list Terms.t ref;
  shared_parameters : int list Terms.t ref;
  lent_parameters : int list Terms.t ref;
  lent_callback_arguments : (int * int list) list Terms.t ref;
  updaters : (constructor_ref * int * int * int) Terms.t ref;
  record_updates : (local list * expression * Kernel.term Calls.t * string list) Terms.t ref;
  clones : Native.clone list ref;
  callable_results : (int * Kernel.simple_type) Terms.t ref;
  parameter_types : Kernel.simple_type list Terms.t ref;
  opaque_results : unit Terms.t ref;
  settled : unit Terms.t ref;
  unsettled_uses : unit Terms.t ref;
  unsigned_identities : Kernel.simple_type Terms.t ref;
  unsigned_functions : unit Terms.t ref;
  equated : Layout.destination list ref;
}

type t = {
  context : Native_lowering.t;
  tables : tables;
  unsigned : (Rust_word.storage * Mapping_entry.t) Types.t;
  protected : unit Terms.t;
  mutable used_unsigned : unit Types.t;
  mutable occupied : Names.t;
  mutable modules : Names.t;
  mutable locations : Names.t;
  mutable current_modules : string list;
  mutable current_destination : Layout.destination option;
  parameter_names : (string, string) Hashtbl.t;
  mutable allocated_parameters : Names.t;
}

let context program = program.context
let tables program = program.tables

(* A path qualified by at least an external crate, each of whose
   components is an identifier, or [crate] first. *)
let valid_path path = List.mapi (fun index name -> policy.identifier name &&
    (not (List.mem name policy.reserved) || index = 0 && name = "crate")) path |> List.for_all Fun.id

let absolute path = match path with "crate" :: _ -> String.concat "::" path | _ -> "::" ^ String.concat "::" path

let natural_path (model : Natural_model.t) path =
  if List.length path < 2 || Internal_error.head path = "crate" || not (valid_path path) then
    raise (Refused [Problem.make ?primary:model.contract.source Problem.MappingPath
        (model.contract.label ^ ": Rust natural model paths require qualified external crate identifiers")]);
  absolute path

let representation_path ?(codec = false) (representation : Mapping.representation) path =
  if not (valid_path path) || (codec && List.length path < 2) then
    raise (Refused [Problem.make ?primary:representation.contract.source Problem.MappingPath
        (representation.contract.label ^ ": Rust representation codecs require qualified external paths")]);
  match path with ["bool"] -> "::core::primitive::bool"
    | [name] -> name | "crate" :: _ -> String.concat "::" path
    | _ -> "::" ^ String.concat "::" path

let create context =
  let control = control context and input = input context in
  Option.iter (fun (model : Natural_model.t) -> List.iter (fun path -> ignore (natural_path model path))
      (model.target_type :: List.map snd model.operations)) (natural context);
  (* A Rust natural that fits a [u64] is a variant of the runtime's own
     type, which no generated code may inspect. *)
  Option.iter (fun (model : Natural_model.t) -> match model.representation with
      | Hybrid ->
          raise (Refused [Problem.make ?primary:model.contract.source Problem.MappingNaturalModel
              (model.contract.label ^ ": the hybrid natural representation is an OCaml one; a Rust runtime keeps small naturals inline in its own type")])
      | External -> ())
    (natural context);
  (* Provider recognition is only a capability query. Re-resolve every actual
     source view under the present signature/world before consuming storage. *)
  let unsigned = List.fold_left (fun found entry ->
      Search_control.step control;
      match Mapping_unsigned.project entry with
      | None -> found
      | Some view ->
          let source = (Mapping_unsigned.entry view).Native_mapping_registry.source_type in
          let view = match Mapping_unsigned.resolve (mapping_context context) input.mappings source with
            | Ok (Some view) -> view
            | Ok None -> refuse Problem.MappingUnsigned "a selected unsigned view could not be revalidated"
            | Error problems -> raise (Refused problems) in
          let storage = match Rust_word.storage_request (Mapping_unsigned.entry view) (Mapping_unsigned.target view) with
            | Ok storage -> storage | Error problems -> raise (Refused problems) in
          Types.add source (storage, entry) found) Types.empty (Mapping.entries input.mappings) in
  let protected = List.fold_left (fun found entry ->
      Search_control.step control;
      List.fold_left (fun found term -> Search_control.step control; Terms.add term () found)
        found (Mapping_entry.protection entry).terms) Terms.empty (Mapping.entries input.mappings) in
  let tables = {values = ref Terms.empty; constants = ref Terms.empty; clone_requirements = ref Terms.empty;
                static_requirements = ref Terms.empty; callable_requirements = ref Terms.empty;
                shared_parameters = ref Terms.empty; lent_parameters = ref Terms.empty;
                lent_callback_arguments = ref Terms.empty; updaters = ref Terms.empty; record_updates = ref Terms.empty;
                clones = ref []; callable_results = ref Terms.empty; parameter_types = ref Terms.empty;
                opaque_results = ref Terms.empty; settled = ref Terms.empty; unsettled_uses = ref Terms.empty;
                unsigned_identities = ref Terms.empty; unsigned_functions = ref Terms.empty; equated = ref []} in
  {context; tables; unsigned; protected; used_unsigned = Types.empty; occupied = Names.empty; modules = Names.empty; locations = Names.empty;
   current_modules = []; current_destination = None; parameter_names = Hashtbl.create 8; allocated_parameters = Names.empty}

let check_representations program =
  let control = control program.context in
  List.iter (fun (representation : Mapping.representation) ->
      Search_control.step control;
      if Option.is_some representation.numerals then
        raise (Refused [Problem.make ?primary:representation.contract.source Problem.MappingUnused
            (representation.contract.label ^ ": numeral conversions serve only OCaml term codecs")]);
      ignore (representation_path representation representation.target);
      Option.iter (fun (codecs : Mapping.codecs) -> List.iter (fun path -> ignore (representation_path ~codec:true representation path))
        [codecs.to_native; codecs.from_native]) representation.codecs) (Mapping.representations (input program.context).mappings)

let unsigned program = program.unsigned
let viewed program source = Types.mem source program.unsigned
let unsigned_storage program source = Option.map fst (Types.find_opt source program.unsigned)
let use_unsigned program source = program.used_unsigned <- Types.add source () program.used_unsigned
let used_unsigned program source = Types.mem source program.used_unsigned

let unsigned_problem program source message =
  let primary = Option.bind (Types.find_opt source program.unsigned) (fun (_, entry) ->
      let origins = Mapping_entry.origins entry in
      match origins.selection with Some _ as site -> site | None -> origins.declaration) in
  raise (Refused [Problem.make ?primary Problem.FunctionalMappingUnsigned message])

let rec unsigned_occurrence program source =
  Search_control.step (control program.context);
  if Types.mem source program.unsigned then Some source else match source with
    | Type_variable _ -> None
    | Type_application (_, arguments, _) -> List.find_map (unsigned_occurrence program) arguments

let location_key file path = file ^ "\000" ^ path
let valid name = policy.identifier name && not (List.mem name Rust_backend.reserved)

let unique program (destination : Layout.destination) =
  let name = Layout.qualified ~separator:"::" destination in
  let key = location_key destination.file name in
  if Names.mem key program.locations then refuse Problem.FunctionalName ("duplicate Rust item name " ^ name ^ " in " ^ destination.file);
  program.locations <- Names.add key program.locations;
  program.occupied <- Names.add destination.name program.occupied

let location program (destination : Layout.destination) =
  Search_control.step (control program.context);
  if not (valid destination.name) then refuse Problem.FunctionalName ("invalid Rust name " ^ destination.name);
  if not (List.for_all valid destination.modules) then
    refuse Problem.FunctionalName "invalid Rust module path";
  program.modules <- List.fold_left (fun names name -> Names.add name names) program.modules destination.modules;
  if not (Layout.portable_path destination.file && policy.file destination.file) then
    refuse Problem.FunctionalLayout "invalid Rust functional output path"

let located program ~file path = Names.mem (location_key file (String.concat "::" path)) program.locations
let occupied program = program.occupied
let modules program = program.modules

let enter program (destination : Layout.destination) =
  program.current_modules <- destination.modules; program.current_destination <- Some destination
let current_modules program = program.current_modules
let current_destination program = program.current_destination

let path destination = Layout.qualified ~separator:"::" destination
let rec prefix a b = match a, b with [], _ -> true
  | x :: xs, y :: ys when String.equal x y -> prefix xs ys
  | _ :: _, ([] | _ :: _) -> false

let qualified program (destination : Layout.destination) =
  Search_control.step (control program.context);
  Option.iter (fun (caller : Layout.destination) -> if caller.file <> destination.file then
      refuse Problem.FunctionalUnitDependency
        ("Rust declaration " ^ path caller ^ " in " ^ caller.file ^ " references " ^ path destination ^
         " in " ^ destination.file ^ "; generated files are independent library crates; place dependent declarations in the same file")) program.current_destination;
  if destination.visibility = Layout.Private && not (prefix destination.modules program.current_modules) then begin
    let caller = Option.fold ~none:"the current declaration" ~some:path program.current_destination in
    refuse Problem.FunctionalVisibility
      ("Rust declaration " ^ caller ^ " cannot reference private item " ^ path destination ^
       "; place the caller in that item's module or a descendant, or explicitly select crate/public visibility for the item")
  end;
  (* A path climbs one module through [super]; one that climbs further
     starts at the crate root, and the printer imports it into the
     referring module. *)
  let rec relative source target = match source, target with
    | x :: xs, y :: ys when String.equal x y -> relative xs ys
    | [], target -> target
    | [_], target -> "super" :: target
    | _ :: _ :: _, _ -> "crate" :: destination.modules in
  String.concat "::" (relative program.current_modules destination.modules @ [destination.name])

let representation_reference program representation path =
  Search_control.step (control program.context);
  (match path, program.current_destination with
   | "crate" :: path, Some caller when located program ~file:caller.file path ->
       raise (Refused [Problem.make ?primary:representation.Mapping.contract.source Problem.MappingNamespace
           (representation.contract.label ^ ": external representation path names a generated declaration in " ^ caller.file ^
            "; select a distinct external implementation")])
   | _, (Some _ | None) -> ());
  representation_path representation path

let codata_path program (view : Codata_external.t) path =
  let contract = Codata_external.contract view in
  let fail code message = raise (Refused [Problem.make ?primary:contract.source code (contract.label ^ ": " ^ message)]) in
  if List.length path < 2 || not (valid_path path) then fail Problem.MappingPath "codata target requires a qualified external Rust path";
  (match path, program.current_destination with
   | "crate" :: path, Some caller when located program ~file:caller.file path ->
       fail Problem.MappingNamespace "codata target path names a generated declaration"
   | _, (Some _ | None) -> ());
  absolute path

let representation program source = match Datatype_layout.find (datatype_layout program.context) source with
  | Some group -> group
  | None -> refuse Problem.FunctionalType
      ("functional type " ^ Symbol_reference.type_text source ^ " has no selected Rust representation; schematic fields need generic dependencies or an explicit enclosing instance layout")

let parameter_scope program =
  Hashtbl.clear program.parameter_names;
  program.allocated_parameters <- Names.union program.occupied program.modules

let fresh_parameter program candidate =
  let rec fresh index = Search_control.step (control program.context);
    let actual = candidate index in
    if Names.mem actual program.allocated_parameters then fresh (index + 1) else actual in
  let actual = fresh 0 in
  program.allocated_parameters <- Names.add actual program.allocated_parameters;
  actual

let parameter program name = match Hashtbl.find_opt program.parameter_names name with
  | Some name -> name
  | None ->
      let start = Hashtbl.length program.parameter_names in
      let actual = fresh_parameter program (fun offset -> match start + offset with
          | 0 -> "T" | 1 -> "U" | 2 -> "V" | 3 -> "W"
          | index -> "T" ^ string_of_int index) in
      Hashtbl.add program.parameter_names name actual; actual

let callback_lending program constant index =
  Option.value ~default:[]
    (Option.bind (Terms.find_opt constant !(program.tables.lent_callback_arguments)) (List.assoc_opt index))

let lend program constant arguments =
  let lent = Option.value ~default:[] (Terms.find_opt constant !(program.tables.lent_parameters)) in
  List.mapi (fun index argument -> if List.mem index lent then Borrow argument else argument) arguments

let named_callback program constant =
  Terms.mem constant !(program.tables.values) &&
  let expected = fst (function_type (type_of constant)) in
  not (List.exists is_function expected) &&
  match Terms.find_opt constant !(program.tables.callable_results) with
  | Some (arity, _) -> arity = List.length expected
  | None -> false

let protected program term = Terms.mem term program.protected

let external_path (operation : Mapping.operation) =
  if List.length operation.target < 2 || not (valid_path operation.target) then
    raise (Refused [Problem.make ?primary:operation.contract.source Problem.MappingPath
        ("Rust operation mapping for " ^ Mapping.operation_name operation ^ " to " ^
         String.concat "::" operation.target ^ " (" ^ operation.contract.label ^
         "): functional operations require an absolute external crate/value path or an explicit crate prefix")]);
  absolute operation.target

let check_operations program =
  let control = control program.context in
  List.iter (fun operation -> Search_control.step control; ignore (external_path operation))
    (Mapping.operations (input program.context).mappings)

let natural_literal model digits =
  match Natural_model.path model Small_literal, Natural_model.path model Literal with
  | Some path, (Some _ | None) when Natural_lowering.fits ~bound:"18446744073709551615" digits ->
      Call (natural_path model path, [Integer_literal digits])
  | (Some _ | None), Some path -> Call (natural_path model path, [Decimal_string digits])
  | (Some _ | None), None -> refuse Problem.MappingNaturalOperation "the Rust natural model does not supply literals"

let encode program source value = match Mapping.representation (input program.context).mappings source with
  | Some ({codecs = Some codecs; _} as representation) ->
      Convert (representation_reference program representation codecs.to_native, codecs.constant_safe, value)
  | Some {codecs = None; _} | None -> value

(* The representation's flag promises a constant-safe constructor, not a
   constant-safe decoder. *)
let decode program source value = match Mapping.representation (input program.context).mappings source with
  | Some ({codecs = Some codecs; _} as representation) ->
      Convert (representation_reference program representation codecs.from_native, false, value)
  | Some {codecs = None; _} | None -> value
