[@@@warning "+4"]

module Names = Map.Make (String)
type t = Target_mapping_package.t Names.t
let empty = Names.empty
let entries state = List.map snd (Names.bindings state)
let find state name = Names.find_opt (Ident.to_string name) state
let register ?control state entry =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  Target_mapping_package.check_bounds ~control entry;
  let name = Ident.to_string (Target_mapping_package.description entry).name in
  match Names.find_opt name state with
  | None -> Names.add name entry state
  | Some previous when Target_mapping_package.same ~control previous entry -> state
  | Some _ -> Refusal.refuse ("conflicting target mapping packages named " ^ name)
let merge ?control states =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  List.fold_left (fun merged state ->
      Search_control.step control;
      Names.fold (fun _ entry merged -> register ~control merged entry) state merged) empty states
let difference left right = if left == right then Names.empty else Names.filter (fun name _ -> not (Names.mem name right)) left
let same_names left right = List.equal String.equal (List.map fst (Names.bindings left)) (List.map fst (Names.bindings right))
let map_origins ?control relocate state =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  let changed = ref false in
  let mapped = Names.map (fun package ->
      let mapped = Target_mapping_package.map_origins ~control relocate package in
      if mapped != package then changed := true;
      mapped) state in
  if !changed then mapped else state
