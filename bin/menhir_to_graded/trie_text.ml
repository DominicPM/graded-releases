(* Binary tries in heap order, and their Graded literals. *)

type 'a t = Leaf | Node of 'a t * 'a option * 'a t

(* The digits of a key after its leading 1, most significant first. *)
let path key =
  if key < 1 then invalid_arg (Printf.sprintf "Trie_text: the key %d is not positive" key);
  let rec digits k acc = if k = 1 then acc else digits (k / 2) ((k mod 2 = 1) :: acc) in
  digits key []

let rec insert trie digits key value =
  match digits, trie with
  | [], Leaf -> Node (Leaf, Some value, Leaf)
  | [], Node (l, None, r) -> Node (l, Some value, r)
  | [], Node (_, Some _, _) -> invalid_arg (Printf.sprintf "Trie_text: the key %d is repeated" key)
  | right :: rest, Leaf ->
      if right then Node (Leaf, None, insert Leaf rest key value) else Node (insert Leaf rest key value, None, Leaf)
  | right :: rest, Node (l, v, r) ->
      if right then Node (l, v, insert r rest key value) else Node (insert l rest key value, v, r)

let of_list entries = List.fold_left (fun trie (key, value) -> insert trie (path key) key value) Leaf entries

let subtrie trie key =
  List.fold_left
    (fun trie right -> match trie with Leaf -> Leaf | Node (l, _, r) -> if right then r else l)
    trie (path key)

let replace trie key replacement =
  let rec go trie = function
    | [] -> replacement
    | right :: rest -> (
        let l, v, r = match trie with Leaf -> (Leaf, None, Leaf) | Node (l, v, r) -> (l, v, r) in
        match (if right then Node (l, v, go r rest) else Node (go l rest, v, r)) with
        | Node (Leaf, None, Leaf) -> Leaf
        | node -> node)
  in
  go trie (path key)

type names = { leaf : string; node : string; just : string; nothing : string }

let indent prefix lines = List.map (fun line -> if line = "" then line else prefix ^ line) lines

let is_comment line = String.starts_with ~prefix:"//" (String.trim line)

let parenthesise lines =
  let rec opening = function
    | line :: rest when is_comment line -> line :: opening rest
    | line :: rest -> ("(" ^ line) :: rest
    | [] -> []
  in
  match List.rev (opening lines) with last :: rest -> List.rev ((last ^ ")") :: rest) | [] -> []

(* Whether the lines of a term, outside their comments, are one argument: a
   name, or a single group in parentheses or brackets. *)
let atomic lines =
  let text = String.concat " " (List.filter (fun line -> not (is_comment line)) (List.map String.trim lines)) in
  let n = String.length text in
  let rec scan i depth =
    if i = n then true
    else
      match text.[i] with
      | '(' | '[' -> scan (i + 1) (depth + 1)
      | ')' | ']' -> scan (i + 1) (depth - 1)
      | ' ' when depth = 0 -> false
      | _ -> scan (i + 1) depth
  in
  n > 0 && scan 0 0

let argument lines = if atomic lines then lines else parenthesise lines

(* The longest node written on one line, short enough to fit at the depths
   that the tables nest to. *)
let one_line = 64

let literal ?(cut = fun _ -> None) names ~root ~value ~comment trie =
  let rec node key t =
    match (t, cut key) with
    | Leaf, _ -> [ names.leaf ]
    | _, Some name when key <> root -> [ name ]
    | _ -> whole key t
  and whole key = function
    | Leaf -> [ names.leaf ]
    | Node (l, v, r) -> (
        let comment_lines = match v, comment key with Some _, Some text -> [ "// " ^ text ] | _ -> [] in
        let held =
          match v with
          | Some x -> (
              match argument (value key x) with
              | [ single ] -> [ Printf.sprintf "(%s %s)" names.just single ]
              | first :: rest -> parenthesise ((names.just ^ " " ^ first) :: indent "  " rest)
              | [] -> invalid_arg "Trie_text.literal: a value has no text")
          | None -> [ names.nothing ]
        in
        let child key subtree = match subtree with Leaf -> [ names.leaf ] | _ -> argument (node key subtree) in
        let lines =
          (names.node :: indent "  " (child (2 * key) l))
          @ indent "  " (comment_lines @ held)
          @ indent "  " (child ((2 * key) + 1) r)
        in
        (* A node without comments that fits on a short line is written on one. *)
        if List.exists is_comment lines then lines
        else
          let single = String.concat " " (List.map String.trim lines) in
          if Layout.length single <= one_line then [ single ] else lines)
  in
  node root trie
