[@@@warning "+4"]

open Graded
module P = Native_array_package
type view = {entry : P.entry; target : P.target}
type instance = {wrap : Kernel.term; operations : (P.role * Kernel.term) list;
                 none : Kernel.term option; some : Kernel.term option}
let entry view = view.entry
let target view = view.target
let evidence {entry; _} =
  let label = "array presentation " ^ Ident.to_string entry.name in
  {Mapping_entry.label; theorem = entry.evidence; origin = entry.origin} ::
  List.concat_map (fun (law : P.law) ->
      let label = P.role_keyword law.role ^ " law " ^ Ident.to_string law.fact in
      List.map (fun theorem -> {Mapping_entry.label; theorem; origin = law.origin}) [law.theorem; law.definition]) entry.laws
let validate (context : Mapping_entry.context) {entry; target} =
  let primary = match target.origin with Some _ as origin -> origin | None -> entry.origin in
  try
    P.admit ~control:context.control ~bound:(context.world) (Theory.signature context.theory) entry;
    if List.exists (fun (declared : P.target) -> declared.backend = target.backend) entry.targets then Ok ()
    else Error [Problem.make ?primary Problem.MappingPresentation
        ("the array presentation is not declared for backend " ^ target.backend)]
  with Kernel.Refused message | Refusal.Refused message -> Error [Problem.make ?primary Problem.MappingPresentation message]
let provider = Mapping_entry.provider ~name:"checked-array-presentation"
    ~subject:(fun {entry; _} -> Mapping_entry.Presentation entry.source_type)
    ~validate ~evidence ~protection:(fun _ -> {Mapping_entry.types = []; terms = []})
let pack ?selection (entry : P.entry) (target : P.target) =
  let selection = match selection with Some _ -> selection | None -> target.origin in
  Mapping_entry.pack ?declaration:entry.origin ?selection provider {entry; target}
let project = Mapping_entry.project provider
let site packed = let origins = Mapping_entry.origins packed in
  match origins.selection with Some _ as source -> source | None -> origins.declaration
let find (context : Mapping_entry.context) mappings ty =
  Search_control.observe context.control @@ fun () ->
  Search_control.step context.control;
  let matching = List.filter_map (fun packed ->
      Search_control.step context.control;
      Option.bind (project packed) (fun view ->
          Option.map (fun (wrap, operations) ->
              packed, {wrap; operations; none = view.entry.none; some = view.entry.some}) (P.at view.entry ty)))
      (Mapping.presentation_entries mappings) in
  match matching with
  | [] -> Ok None
  | [packed, instance] -> Result.map (fun () -> Some instance) (Mapping_entry.validate context packed)
  | (first, _) :: others ->
      Error [Problem.make ?primary:(site first)
          ~related:(List.filter_map (fun (other, _) -> Option.map (fun source -> source, "also presents this type")
              (site other)) others)
          Problem.MappingConflict "more than one selected array presentation covers the same source type"]
let views (context : Mapping_entry.context) mappings =
  Search_control.observe context.control @@ fun () ->
  List.fold_left (fun found packed ->
      Result.bind found (fun views -> match project packed with
        | None -> Ok views
        | Some view -> Result.map (fun () -> views @ [view]) (Mapping_entry.validate context packed)))
    (Ok []) (Mapping.presentation_entries mappings)
