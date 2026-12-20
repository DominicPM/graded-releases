[@@@warning "+4"]

open Graded
open Kernel

type observer = {source : term; target : string list}
type t = {backend : string; codata : Source_codata.t; target_type : string list; observers : observer list; contract : External_contract.t}

let backend value = value.backend
let source_type value = value.codata.ty
let target_type value = value.target_type
let contract value = value.contract
let observer value source =
  List.find_map (fun item -> if term_equal source item.source then Some item.target else None) value.observers

let validate context value =
  let fail message = Error [Problem.make ?primary:value.contract.source Problem.CodataContract
      (value.contract.label ^ ": " ^ message)] in
  let errors = External_contract.problems value.contract (value.target_type :: List.map (fun item -> item.target) value.observers) in
  match Source_codata.find context.Mapping_entry.theory value.codata.ty with
  | None -> fail "source type is not a registered codata instance"
  | Some actual ->
      let same left right = term_equal left.Source_codata.constant right.Source_codata.constant in
      if not (List.equal same actual.observations value.codata.observations) then
        fail "registered observations changed"
      else if errors <> [] then Error errors
      else if List.length actual.observations <> List.length value.observers ||
        not (List.for_all (fun (observation : Source_codata.observation) ->
          List.length (List.filter (fun item -> term_equal item.source observation.constant) value.observers) = 1)
            actual.observations) then
        fail "each registered observation must be mapped exactly once at this instance"
      else Ok ()

let metadata value =
  let module J = Graded_wire.Json in
  let path segments = J.Array (List.map (fun segment -> J.String segment) segments) in
  J.Object ["backend", J.String value.backend;
    "targetType", path value.target_type;
    "observers", J.Array (List.map (fun item ->
        J.Object ["source", J.String (fst (Syntax.destruct_constant item.source)); "target", path item.target]) value.observers);
    "contract", J.Object ["label", J.String value.contract.label; "statement", J.String value.contract.statement;
        "source", Option.fold ~none:J.Null ~some:Problem.location_json value.contract.source;
        "evidence", J.String "external-contract"]]

let provider = Mapping_entry.provider_with_metadata ~name:"external codata observation contract"
    ~subject:(fun value -> Mapping_entry.Representation value.codata.ty)
    ~validate
    ~evidence:(fun value ->
        List.mapi (fun index theorem -> Mapping_entry.{label = "corecursor observation " ^ string_of_int index; theorem; origin = value.contract.source})
          value.codata.unfold_simps @
        [Mapping_entry.{label = "coinduction"; theorem = value.codata.coinduct; origin = value.contract.source}])
    ~protection:(fun value -> Mapping_entry.{types = []; terms = List.map (fun item -> item.source) value.observers}) ~metadata

let project entry = Mapping_entry.project provider entry
let make ?(world = World.intuitionistic) theory ~backend ~source_type ~target_type ~observers ~(contract : External_contract.t) =
  match Source_codata.find theory source_type with
  | None -> Error [Problem.make ?primary:contract.source Problem.CodataContract
      (contract.label ^ ": source type is not a registered codata instance")]
  | Some codata when List.compare_lengths codata.observations observers <> 0 ->
      Error [Problem.make ?primary:contract.source Problem.CodataContract "each registered observation must be mapped exactly once at this instance"]
  | Some codata ->
      let errors = External_contract.problems contract (target_type :: List.map (fun item -> item.target) observers) in
      if errors <> [] then Error errors else
      let entry = Mapping_entry.pack ?declaration:contract.source provider {backend; codata; target_type; observers; contract} in
      (match Mapping_entry.validate (Mapping_entry.context ~world theory) entry with Ok () -> Ok entry | Error errors -> Error errors)

let observers value = value.observers

let first_order_boundary ?control ~codata ~represented source =
  let control = Search_control.resolve control in
  let variables = Type_parameters.names ~control in
  let rec check source =
    Search_control.step control;
    if codata source then variables source = [] else if represented source then false else
    match source with
    | Type_variable _ -> false
    | Type_application (symbol, arguments, _) -> not (symbol_equal symbol Syntax.function_symbol) &&
        List.for_all check arguments in
  check source
