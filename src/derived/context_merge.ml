[@@@warning "+4"]

(** Import joins have canonical ordering; ancestor order grants no priority. *)

exception Conflict of string

let refuse kind detail = raise (Conflict ("conflicting imported " ^ kind ^ " " ^ detail))

let union ~compare lists = List.sort_uniq compare (List.concat lists)

(* Each name's first value, in the contexts' order, is kept, and the first
   later value at that name that differs from it is its conflict; only the
   distinct values are sorted, so the cost is one lookup for each value
   given, however many contexts repeat it. *)
let named ?conflict ~kind ~key ~equal lists =
  let size = match lists with first :: _ -> max 16 (List.length first) | [] -> 16 in
  let names = Hashtbl.create size and conflicts = Hashtbl.create 8 in
  List.iter (List.iter (fun value ->
      let name = key value in
      match Hashtbl.find_opt names name with
      | None -> Hashtbl.add names name value
      | Some old when old == value || equal old value -> ()
      | Some old -> if not (Hashtbl.mem conflicts name) then Hashtbl.add conflicts name (old, value))) lists;
  let least = Hashtbl.fold (fun name pair least -> match least with
      | Some (known, _) when String.compare known name <= 0 -> least
      | Some _ | None -> Some (name, pair)) conflicts None in
  Option.iter (fun (name, (old, value)) ->
      let detail = match conflict with Some describe -> describe old value | None -> name in
      refuse kind detail) least;
  Hashtbl.fold (fun name value found -> (name, value) :: found) names []
  |> List.sort (fun (a, _) (b, _) -> String.compare a b)
  |> List.map snd

(* Whether every entry of [small] is in [large], physically. *)
let holds ~for_all ~find_opt small large =
  for_all (fun name value -> match find_opt name large with Some held -> held == value | None -> false) small

let named_maps ?conflict ~kind ~empty ~union ~for_all ~find_opt ~equal maps =
  let distinct = List.rev (List.fold_left (fun distinct map ->
      if List.memq map distinct then distinct else map :: distinct) [] maps) in
  let holds = holds ~for_all ~find_opt in
  match distinct with
  | [] -> empty
  | first :: rest ->
      let conflicts = ref [] in
      let merged = List.fold_left (fun merged map ->
          if holds map merged then merged
          else if holds merged map then map
          else union (fun name left right ->
              if not (left == right || equal left right) then conflicts := (name, left, right) :: !conflicts;
              Some left) merged map) first rest in
      (* The least name, at the first pair found there. *)
      let least = List.fold_left (fun least ((name, _, _) as found) -> match least with
          | Some (known, _, _) when String.compare known name < 0 -> least
          | Some _ | None -> Some found) None !conflicts in
      match least with
      | None -> merged
      | Some (name, left, right) ->
          refuse kind (match conflict with Some describe -> describe name left right | None -> name)

let grouped ~compare groups =
  let collected = Hashtbl.create 64 in
  List.iter (List.iter (fun (key, values) ->
      Hashtbl.replace collected key (values :: Option.value ~default:[] (Hashtbl.find_opt collected key)))) groups;
  Hashtbl.fold (fun key parts found -> (key, List.sort_uniq compare (List.concat parts)) :: found) collected []
  |> List.sort (fun (a, _) (b, _) -> String.compare a b)

let difference ~compare left right =
  match right with
  | [] -> left
  | _ ->
      let known = Array.of_list (List.sort_uniq compare right) in
      let mem value =
        let rec search low high =
          low < high && (let middle = (low + high) / 2 in
                         match compare value known.(middle) with
                         | 0 -> true
                         | order when order < 0 -> search low middle
                         | _ -> search (middle + 1) high) in
        search 0 (Array.length known) in
      List.filter (fun value -> not (mem value)) left

let named_difference ~key left right =
  let names = Hashtbl.create (List.length right) in
  List.iter (fun value -> Hashtbl.replace names (key value) ()) right;
  List.filter (fun value -> not (Hashtbl.mem names (key value))) left

let grouped_difference ~compare left right =
  let groups = Hashtbl.create (List.length right) in
  List.iter (fun (key, values) -> Hashtbl.replace groups key values) right;
  List.filter_map (fun (key, values) ->
      let values = match Hashtbl.find_opt groups key with
        | Some known -> difference ~compare values known
        | None -> values in
      if values = [] then None else Some (key, values)) left
