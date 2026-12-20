[@@@warning "+4"]

open Graded
module P = Native_natural_package
type view = {entry : P.entry; target : P.target; model : Natural_model.t option}
let entry view = view.entry
let target view = view.target
let model view = view.model
let evidence {entry; _} =
  List.concat_map (fun (law : P.law) ->
      let label = P.role_keyword law.role ^ " law " ^ Ident.to_string law.fact in
      List.map (fun theorem -> {Mapping_entry.label; theorem; origin = law.origin})
        (law.theorem :: law.definition :: law.auxiliary)) entry.laws
let validate (context : Mapping_entry.context) {entry; target; model} =
  let primary = match target.origin with Some _ as origin -> origin | None -> entry.origin in
  try
    P.admit ~control:context.control ~bound:(context.world) (Theory.signature context.theory) entry;
    if List.exists (fun (declared : P.target) -> declared.backend = target.backend) entry.targets then
      Option.fold ~none:(Ok ()) ~some:Natural_model.validate model
    else Error [Problem.make ?primary Problem.MappingNatural
        ("the natural presentation is not declared for backend " ^ target.backend)]
  with Kernel.Refused message | Refusal.Refused message -> Error [Problem.make ?primary Problem.MappingNatural message]
let metadata {target; model; _} =
  let module J = Graded_wire.Json in
  let path segments = J.Array (List.map (fun segment -> J.String segment) segments) in
  let role = Natural_model.role_name in
  J.Object ["backend", J.String target.backend;
    "model", Option.fold ~none:J.Null ~some:(fun model -> J.Object ([
        "type", path model.Natural_model.target_type;
        "operations", J.Array (List.map (fun (operation, target) ->
            J.Object ["role", J.String (role operation); "path", path target]) model.operations)] @
        (* An external model, the default, records no representation. *)
        (match model.representation with
         | External -> []
         | Hybrid -> ["representation", J.String (Natural_model.representation_name model.representation)]) @ [
        "contract", J.Object ["label", J.String model.contract.label;
          "statement", J.String model.contract.statement;
          "source", Option.fold ~none:J.Null ~some:Problem.location_json model.contract.source;
          "evidence", J.String "external-contract"]])) model]
let provider = Mapping_entry.provider_with_metadata ~name:"checked-natural-presentation"
    ~subject:(fun _ -> Mapping_entry.Presentation Syntax.nat_type)
    ~validate ~evidence ~protection:(fun _ -> {Mapping_entry.types = []; terms = []}) ~metadata
let pack ?selection ?model (entry : P.entry) (target : P.target) =
  let selection = match selection with Some _ -> selection | None -> target.origin in
  Mapping_entry.pack ?declaration:entry.origin ?selection provider {entry; target; model}
let project = Mapping_entry.project provider
let find (context : Mapping_entry.context) mappings =
  Search_control.observe context.control @@ fun () ->
  Search_control.step context.control;
  match List.filter_map (fun packed -> Option.map (fun view -> packed, view) (project packed))
          (Mapping.presentation_entries mappings) with
  | [] -> Ok None
  | (packed, view) :: _ -> Result.map (fun () -> Some view) (Mapping_entry.validate context packed)
