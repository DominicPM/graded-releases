[@@@warning "+4"]

(** Discrimination nets; see the interface. *)
open Kernel

(** An application's head, a constant by its declaration's stamp or a
    variable by its name, with the number of its arguments. *)
type key = Constant_key of int * int | Variable_key of string * int

let arity = function Constant_key (_, n) | Variable_key (_, n) -> n

module Keys = Map.Make (struct
  type t = key

  let compare a b =
    match a, b with
    | Constant_key (stamp, n), Constant_key (stamp', n') ->
        (match Int.compare stamp stamp' with 0 -> Int.compare n n' | order -> order)
    | Variable_key (name, n), Variable_key (name', n') ->
        (match String.compare name name' with 0 -> Int.compare n n' | order -> order)
    | Constant_key _, Variable_key _ -> -1
    | Variable_key _, Constant_key _ -> 1
end)

type step = Star | Key of key

type path = step list

(** The key of a term's head, with its arguments, or [None] when the head
    is an abstraction. *)
let head_key tm =
  match Syntax.strip_applications tm with
  | Constant (symbol, _), arguments -> Some (Constant_key (symbol.stamp, List.length arguments), arguments)
  | Variable { var_name = name; _ }, arguments -> Some (Variable_key (name, List.length arguments), arguments)
  | (Abstraction _ | Application _), _ -> None

let path ~star pattern =
  let rec go acc root = function
    | [] -> List.rev acc
    | tm :: rest ->
        if star ~root tm then go (Star :: acc) false rest
        else
          match head_key tm with
          | Some (key, arguments) -> go (Key key :: acc) false (arguments @ rest)
          | None -> go (Star :: acc) false rest in
  go [] true [ pattern ]

(** A node of the net: where a wildcard leads, where each key leads, and
    the patterns whose paths end here, each with its place in the order. *)
type 'a node = { star : 'a node option; children : 'a node Keys.t; ends : (int * 'a) list }

(** A net: its root, and the place in the order before its first pattern,
    which a pattern added first takes. *)
type 'a t = { root : 'a node; before : int }

let empty = { star = None; children = Keys.empty; ends = [] }

let rec insert node path entry =
  match path with
  | [] -> { node with ends = entry :: node.ends }
  | Star :: rest -> { node with star = Some (insert (Option.value ~default:empty node.star) rest entry) }
  | Key key :: rest ->
      let extend child = Some (insert (Option.value ~default:empty child) rest entry) in
      { node with children = Keys.update key extend node.children }

let build entries =
  let add (index, net) (path, value) = (index + 1, insert net path (index, value)) in
  { root = snd (List.fold_left add (0, empty) entries); before = -1 }

let prepend net path value = { root = insert net.root path (net.before, value); before = net.before - 1 }

(* The net with the patterns that [gone] refuses removed from the end of
   [path]; the nodes on the way are copied, the rest shared. *)
let rec without node path gone =
  match path with
  | [] -> { node with ends = List.filter (fun (_, value) -> not (gone value)) node.ends }
  | Star :: rest -> (match node.star with
      | Some next -> { node with star = Some (without next rest gone) }
      | None -> node)
  | Key key :: rest -> (match Keys.find_opt key node.children with
      | Some next -> { node with children = Keys.add key (without next rest gone) node.children }
      | None -> node)

let remove net path gone = { net with root = without net.root path gone }

(** The nodes reached from [node] by passing over [count] whole subterms of
    the paths through it. *)
let rec skip node count acc =
  if count = 0 then node :: acc
  else
    let acc = match node.star with Some next -> skip next (count - 1) acc | None -> acc in
    Keys.fold (fun key child acc -> skip child (count - 1 + arity key) acc) node.children acc

let candidates ~wild net tm =
  let found = ref [] in
  let rec visit node pending =
    match pending with
    | [] -> found := List.rev_append node.ends !found
    | t :: rest -> (
        let key = if wild t then None else head_key t in
        match key with
        | None -> List.iter (fun next -> visit next rest) (skip node 1 [])
        | Some (key, arguments) ->
            Option.iter (fun next -> visit next rest) node.star;
            Option.iter (fun next -> visit next (arguments @ rest)) (Keys.find_opt key node.children)) in
  visit net.root [ tm ];
  List.map snd (List.sort_uniq (fun (i, _) (j, _) -> Int.compare i j) !found)
