[@@@warning "+4"]

open Graded
module P = Native_datatype_package
type view = {entry : P.entry; target : P.target}
let entry view = view.entry
let target view = view.target
let evidence {entry; _} =
  let label = Printf.sprintf "%s presentation %s" (P.kind entry.presentation) (Ident.to_string entry.name) in
  List.map (fun theorem -> {Mapping_entry.label; theorem; origin = entry.origin}) entry.evidence
let validate (context : Mapping_entry.context) {entry; target} =
  let primary = match target.origin with Some _ as origin -> origin | None -> entry.origin in
  try
    P.admit ~control:context.control ~bound:(context.world) (Theory.signature context.theory) entry;
    if List.exists (fun (declared : P.target) -> declared.backend = target.backend) entry.targets then Ok ()
    else Error [Problem.make ?primary Problem.MappingPresentation
        ("the presentation is not declared for backend " ^ target.backend)]
  with Kernel.Refused message | Refusal.Refused message -> Error [Problem.make ?primary Problem.MappingPresentation message]
let provider = Mapping_entry.provider ~name:"checked-datatype-presentation"
    ~subject:(fun {entry; _} -> Mapping_entry.Presentation entry.source_type)
    ~validate ~evidence ~protection:(fun _ -> {Mapping_entry.types = []; terms = []})
let pack ?selection (entry : P.entry) (target : P.target) =
  let selection = match selection with Some _ -> selection | None -> target.origin in
  Mapping_entry.pack ?declaration:entry.origin ?selection provider {entry; target}
let project = Mapping_entry.project provider
let connectives (context : Mapping_entry.context) mappings =
  Search_control.observe context.control @@ fun () ->
  List.fold_left (fun found packed -> Result.bind found (fun found ->
      Search_control.step context.control;
      match project packed with
      | Some {entry; _} when Native_datatype_package.is_boolean entry.presentation && not (List.is_empty entry.laws) ->
          Result.map (fun () -> found @ List.filter_map (fun (law : P.law) -> match law.operation with
              | P.Connective connective ->
                  Option.map (fun operation -> connective, operation, law.theorem) (P.find entry law.operation)
              | P.Scan _ | P.Alternative -> None)
              entry.laws)
            (Mapping_entry.validate context packed)
      | _ -> Ok found)) (Ok []) (Mapping.presentation_entries mappings)
let find (context : Mapping_entry.context) mappings ty =
  Search_control.observe context.control @@ fun () ->
  Search_control.step context.control;
  let matching = List.filter_map (fun packed ->
      Search_control.step context.control;
      Option.bind (project packed) (fun view ->
          Option.map (fun presentation -> packed, presentation) (P.at view.entry ty)))
      (Mapping.presentation_entries mappings) in
  match matching with
  | [] -> Ok None
  | [packed, presentation] -> Result.map (fun () -> Some presentation) (Mapping_entry.validate context packed)
  | (first, _) :: others ->
      let site packed = let origins = Mapping_entry.origins packed in
        match origins.selection with Some _ as source -> source | None -> origins.declaration in
      Error [Problem.make ?primary:(site first)
          ~related:(List.filter_map (fun (other, _) -> Option.map (fun source -> source, "also presents this type")
              (site other)) others)
          Problem.MappingConflict "more than one selected presentation covers the same source type"]
let scans (context : Mapping_entry.context) mappings =
  Search_control.observe context.control @@ fun () ->
  List.fold_left (fun found packed -> Result.bind found (fun found ->
      Search_control.step context.control;
      match project packed with
      | None -> Ok found
      | Some {entry; _} ->
      match entry.presentation, entry.answers with
      | P.List _, Some (falsity, truth) ->
          Result.bind (Mapping_entry.validate context packed) (fun () ->
          (* The scans answer in a native Boolean only where a selected
             presentation presents their Boolean with the same values. *)
          Result.map (fun answered -> match answered with
            | Some (P.Boolean selected) when Kernel.term_equal selected.falsity falsity
                                             && Kernel.term_equal selected.truth truth ->
                found @ List.filter_map (fun (law : P.law) -> match law.operation with
                  | P.Scan scan -> Option.map (fun operation -> scan, operation, law.theorem) (P.find entry law.operation)
                  | P.Connective _ | P.Alternative -> None) entry.laws
            | Some (P.Boolean _ | P.Option _ | P.List _ | P.Tuple _) | None -> found)
            (find context mappings (Kernel.type_of truth)))
      | (P.Boolean _ | P.Option _ | P.List _ | P.Tuple _), (Some _ | None) -> Ok found)) (Ok [])
    (Mapping.presentation_entries mappings)
let alternatives (context : Mapping_entry.context) mappings =
  Search_control.observe context.control @@ fun () ->
  List.fold_left (fun found packed -> Result.bind found (fun found ->
      Search_control.step context.control;
      match project packed with
      | Some ({entry = {presentation = P.Option _; _}; _} as view) ->
          (match P.find view.entry P.Alternative, List.find_opt (fun (law : P.law) -> law.operation = P.Alternative) view.entry.laws with
           | Some operation, Some law ->
               Result.map (fun () -> found @ [operation, law.theorem]) (Mapping_entry.validate context packed)
           | (Some _ | None), _ -> Ok found)
      | Some {entry = {presentation = P.Boolean _ | P.List _ | P.Tuple _; _}; _} | None -> Ok found)) (Ok [])
    (Mapping.presentation_entries mappings)
