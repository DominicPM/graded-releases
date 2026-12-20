[@@@warning "+4"]

(** Tagged declarations; see the interface. *)
open Graded

module Names = Map.Make (String)

type item = { entity : Documentation.entity; theory : Theory_name.t; tags : Documentation.tag list; line : int }

type collected = { by_theory : item list Names.t; by_entity : Documentation.tag list Documentation.Entities.t }

type t = { registry : Tag_registry.t; collected : collected Atomic.t }

let create registry =
  {registry; collected = Atomic.make {by_theory = Names.empty; by_entity = Documentation.Entities.empty}}

let item theory entity documentation =
  match Documentation.tags documentation with
  | [] -> None
  | tags ->
      let span = Documentation.span (Documentation.source documentation) in
      Some {entity; theory; tags; line = (Source.position span.source span.start).line + 1}

let add tagged name (checked : Theory_document.Presentation.t) =
  let own = Option.bind (Theory.documentation checked.theory (Documentation.theory_entity name))
      (item name (Documentation.theory_entity name)) in
  let declared = List.concat_map (fun (command, (result : Theory_document.Presentation.result)) ->
      List.filter_map (fun (entities, documentation) ->
          Option.bind (Entity_index.primary command entities) (fun entity -> item name entity documentation))
        result.documented) (Entity_index.commands name checked) in
  let items = Option.to_list own @ declared in
  let key = Theory_name.to_string name in
  let rec record () =
    let found = Atomic.get tagged.collected in
    if not (Names.mem key found.by_theory) then begin
      let collected = {
        by_theory = Names.add key items found.by_theory;
        by_entity = List.fold_left (fun found item -> Documentation.Entities.add item.entity item.tags found)
            found.by_entity items} in
      if not (Atomic.compare_and_set tagged.collected found collected) then record ()
    end in
  record ()

let build registry presentations =
  let tagged = create registry in
  List.iter (fun (name, checked) -> add tagged name checked) presentations;
  tagged

let registry tagged = tagged.registry

let items tagged = List.concat_map snd (Names.bindings (Atomic.get tagged.collected).by_theory)

let written_in tagged theory =
  Option.value ~default:[] (Names.find_opt (Theory_name.to_string theory) (Atomic.get tagged.collected).by_theory)

let tags tagged entity = Option.value ~default:[] (Documentation.Entities.find_opt entity (Atomic.get tagged.collected).by_entity)

let members tagged (set : Tag_registry.set) =
  List.filter (fun item -> List.exists (fun (tag : Documentation.tag) -> tag.set = set.name) item.tags) (items tagged)

let problems tagged =
  List.concat_map (fun item ->
      List.filter_map (fun tag ->
          Option.map (fun problem -> item, tag, problem) (Tag_registry.check tagged.registry tag)) item.tags) (items tagged)
