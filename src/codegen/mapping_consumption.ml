[@@@warning "+4"]

open Graded

let subject_text = function
  | Mapping_entry.Representation ty -> "type " ^ Symbol_reference.type_text ty
  | Presentation ty -> "presented type " ^ Symbol_reference.type_text ty
  | Operation term ->
      let[@warning "-4"] name = match term with Kernel.Constant (symbol, _) -> symbol.name | _ -> "<nonconstant>" in
      "operation " ^ name ^ " : " ^ Symbol_reference.type_text (Kernel.type_of term)

let require_external_entries ?control ~backend ~consumer entries =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let bytes = ref 0 in
  let problems = List.filter_map (fun entry ->
      Search_control.step control;
      if Mapping.is_external_entry entry then None else
      let origins = Mapping_entry.origins entry in
      let primary = match origins.selection with Some _ as source -> source | None -> origins.declaration in
      let related = match origins.declaration, primary with
        | Some declaration, Some selected when Source.compare_range declaration selected <> 0 ->
            [declaration, "mapping provider declaration"]
        | _ -> [] in
      let message = consumer ^ " for backend " ^ backend ^ " does not support mapping provider " ^
        Mapping_entry.provider_name entry ^ " for " ^ subject_text (Mapping_entry.subject entry) in
      if String.length message > 131_072 - !bytes then
        raise (Search_control.Resource_limit "mapping consumption diagnostics exceed 128 KiB");
      bytes := !bytes + String.length message;
      Some (Problem.make ?primary ~related Problem.MappingUnsupported message)) entries in
  if List.is_empty problems then Ok () else Error problems

let require_external ?control ~backend ~consumer mappings =
  let control = Search_control.resolve control in
  require_external_entries ~control ~backend ~consumer (Mapping.entries mappings)

type support = control:Search_control.t -> Mapping_entry.t -> (unit, Problem.t list) result

let require_supported_entries ?control ~support entries =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let bytes = ref 0 in
  let charge text =
    if String.length text > 131_072 - !bytes then
      raise (Search_control.Resource_limit "mapping consumption diagnostics exceed 128 KiB");
    bytes := !bytes + String.length text in
  let problems = List.fold_left (fun found entry ->
      Search_control.step control;
      match support ~control entry with
      | Ok () -> found
      | Error problems ->
          let problems = if problems <> [] then problems else
            let origins = Mapping_entry.origins entry in
            let primary = match origins.selection with Some _ as source -> source | None -> origins.declaration in
            [Problem.make ?primary Problem.MappingSupport
              ("mapping support hook refused provider " ^ Mapping_entry.provider_name entry ^ " without a diagnostic")] in
          List.iter (fun problem ->
              Search_control.step control;
              charge (Problem.code_name problem.Problem.code); charge problem.message;
              List.iter (fun (_, label) -> Search_control.step control; charge label) problem.related) problems;
          List.rev_append problems found) [] entries in
  if List.is_empty problems then Ok () else Error (List.rev problems)

let require_supported ?control ~support mappings =
  let control = Search_control.resolve control in
  require_supported_entries ~control ~support (Mapping.entries mappings)
