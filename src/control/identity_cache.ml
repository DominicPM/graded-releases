[@@@warning "+4"]

type ('key, 'value) t = {
  entries : ('key * 'value) list ref Domain.DLS.key;
  capacity : int;
  same : 'key -> 'key -> bool;
}

let create ~capacity ~same =
  if capacity < 1 then invalid_arg "Identity_cache.create: capacity must be positive";
  let entries = Domain.DLS.new_key (fun () -> ref []) in
  Domain_cache.register (fun () -> Domain.DLS.set entries (ref []));
  {entries; capacity; same}

(* A key found is moved to the front, so that the entry leaving a full
   cache is the one least recently used, not the one first computed: a value
   every request asks for stays while those each asks for once pass through. *)
let find_or_compute cache key compute =
  let entries = Domain.DLS.get cache.entries in
  let rec take = function
    | [] -> None
    | ((candidate, value) as entry) :: rest ->
        if cache.same candidate key then Some (value, rest)
        else Option.map (fun (value, rest) -> (value, entry :: rest)) (take rest) in
  match !entries with
  | (candidate, value) :: _ when cache.same candidate key -> value
  | current ->
      match take current with
      | Some (value, rest) -> entries := (key, value) :: rest; value
      | None ->
          let value = Work_budget.uncharged compute in
          (* Read after computing: the computation may have added entries. *)
          entries := (key, value) :: List.filteri (fun index _ -> index < cache.capacity - 1) !entries;
          value
