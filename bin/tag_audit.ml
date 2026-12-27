(** The tag audit; see the interface. *)
open Graded
module Registry = Graded_presentation.Tag_registry
module Index = Graded_presentation.Tag_index

type entry = { id : string; code : string; area : string; name : string }

type listing = entry list

let read_list path =
  let text = In_channel.with_open_bin path In_channel.input_all in
  List.filter_map (fun (number, line) ->
      let line = if String.ends_with ~suffix:"\r" line then String.sub line 0 (String.length line - 1) else line in
      if String.trim line = "" then None
      else match String.split_on_char '\t' line with
        | id :: code :: area :: name :: _ when Registry.key_error Registry.Catalogue id = None && name <> "" ->
            Some {id; code; area; name}
        | _ ->
            Refusal.refuse (Printf.sprintf "%s:%d: a row of the list has a catalogue key, an MSC code, an MSC area and a \
                                      theorem name, separated by tabs" path number))
    (List.mapi (fun index line -> index + 1, line) (String.split_on_char '\n' text))

let run inputs ~against theories =
  Graded_presentation.Library_documentation.verify inputs;
  let registry = Graded_presentation.Library_documentation.tags inputs in
  let list = against in
  let theories = List.map (fun (theory, checked) ->
      theory, Theory_document.presentation_of_checked checked) theories in
  let tagged = Index.build registry theories in
  let items = Index.items tagged in
  let failures = ref 0 in
  let report (item : Index.item) message =
    incr failures;
    print_endline (Check_output.finding ~file:(Graded_editor.Workspace.file item.theory) ~line:item.line Error
                     (Printf.sprintf "%s %s: %s" (Documentation.kind_name item.entity.kind) (Ident.to_string item.entity.name)
                        message)) in
  List.iter (fun (set : Registry.set) ->
      Printf.printf "%d declarations tagged %s\n" (List.length (Index.members tagged set)) set.name) registry;
  List.iter (fun ((item : Index.item), tag, problem) ->
      report item (Printf.sprintf "#%s %s" (Documentation.tag_to_string tag)
        (match problem with
         | Registry.Unknown_set -> "is of a set the documentation registry does not register"
         | Bad_key reason -> "has a key that does not fit its set: " ^ reason))) (Index.problems tagged);
  (* A tag written on several declarations. *)
  let written = Hashtbl.create 64 in
  List.iter (fun (item : Index.item) ->
      List.iter (fun tag ->
          let name = Documentation.tag_to_string tag in
          Hashtbl.replace written name (Hashtbl.find_opt written name |> Option.value ~default:[] |> fun more -> item :: more))
        item.tags) items;
  Hashtbl.fold (fun name found shared -> if List.length found > 1 then (name, List.rev found) :: shared else shared) written []
  |> List.sort compare
  |> List.iter (fun (name, found) ->
      Printf.printf "#%s is tagged on %d declarations: %s\n" name (List.length found)
        (String.concat ", " (List.map (fun (item : Index.item) -> Ident.to_string item.entity.name) found)));
  Option.iter (fun entries ->
      let catalogues = List.filter (fun (set : Registry.set) ->
          match set.key_kind with Registry.Wikidata | Catalogue -> true | Ordinal | Keyless -> false) registry in
      let keys = List.concat_map (fun (item : Index.item) ->
          List.filter_map (fun (tag : Documentation.tag) ->
              if List.exists (fun (set : Registry.set) -> set.name = tag.set) catalogues
              then Option.map (fun key -> item, tag, key) tag.key else None) item.tags) items in
      let known = List.map (fun entry -> entry.id) entries in
      List.iter (fun ((item : Index.item), tag, key) ->
          if not (List.mem key known) then
            report item (Printf.sprintf "#%s is not an entry of the list" (Documentation.tag_to_string tag))) keys;
      let untagged = List.filter (fun entry -> not (List.exists (fun (_, _, key) -> key = entry.id) keys)) entries in
      List.iter (fun area ->
          let members = List.filter (fun entry -> entry.area = area) untagged in
          Printf.printf "%s: %d of %d entries untagged\n" area (List.length members)
            (List.length (List.filter (fun entry -> entry.area = area) entries));
          List.iter (fun entry -> Printf.printf "  %s %s %s\n" entry.id entry.code entry.name) members)
        (List.sort_uniq String.compare (List.map (fun entry -> entry.area) untagged));
      Printf.printf "%d of %d entries tagged\n" (List.length entries - List.length untagged) (List.length entries)) list;
  Graded_presentation.Library_documentation.verify inputs;
  if !failures = 0 then 0 else 1
