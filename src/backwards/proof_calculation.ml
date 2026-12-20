(** The state of a calculation: nothing yet, a relation chain being composed,
    or a collection of facts being accumulated. *)

type t = Empty | Relation of Kernel.thm | Collection of Kernel.thm list

let kind = function Empty -> `Empty | Relation _ -> `Relation | Collection _ -> `Collection

let empty = Empty
let facts = function Empty -> [] | Relation th -> [th] | Collection reversed -> List.rev reversed

let moreover ?(command = "moreover") state current =
  if current = [] then Refusal.refuse (command ^ " requires a current fact");
  match state with
  | Empty -> Collection (List.rev current)
  | Collection reversed -> Collection (List.rev_append current reversed)
  | Relation _ -> Refusal.refuse "finish the relation calculation before accumulating separate facts"

let also ~control ~bound ~available ?dictionaries ?explicit rules state current =
  let theorem = match current with [th] -> th | _ -> Refusal.refuse "also requires exactly one current relation fact" in
  match state with
  | Empty ->
      if Option.is_some explicit then Refusal.refuse "a first calculation step has no preceding fact to compose";
      Relation theorem
  | Collection _ -> Refusal.refuse "finish the fact collection before starting a relation calculation"
  | Relation previous -> Relation (Calculation_rules.compose ~control ~bound ~facts:available ?dictionaries ?explicit rules previous theorem)
