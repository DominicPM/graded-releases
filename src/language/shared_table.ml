[@@@warning "+4"]

module type Value = sig
  type t

  val same : t -> t -> bool
end

module Make (Value : Value) = struct
  (* A leaf holds the entries whose names have one hash, in name order. A
     branch splits the hashes below it at the lowest bit in which they
     differ, above the [prefix] they share, and has two non-empty children,
     so a set of names has one shape. *)
  type t =
    | Empty
    | Leaf of { digest : int; hash : int; entries : (string * Value.t) list }
    | Branch of { digest : int; prefix : int; bit : int; zero : t; one : t }

  let digest = function Empty -> 0 | Leaf {digest; _} | Branch {digest; _} -> digest

  let mix seed value = (seed * 65599 + value) land max_int

  let same_entries = List.equal (fun (name, value) (name', value') -> String.equal name name' && Value.same value value')

  module Nodes = Weak.Make (struct
      type nonrec t = t

      let equal left right = match left, right with
        | Leaf l, Leaf m -> l.hash = m.hash && same_entries l.entries m.entries
        | Branch b, Branch c -> b.prefix = c.prefix && b.bit = c.bit && b.zero == c.zero && b.one == c.one
        | (Empty | Leaf _ | Branch _), _ -> false

      let hash = digest
    end)

  let nodes = Nodes.create 4096

  let lock = Mutex.create ()

  let shared node = Mutex.protect lock (fun () -> Nodes.merge nodes node)

  let empty = Empty

  let leaf hash = function
    | [] -> Empty
    | entries -> shared (Leaf {digest = mix (mix 1 hash) (List.length entries); hash; entries})

  let branch prefix bit zero one = match zero, one with
    | Empty, other | other, Empty -> other
    | (Leaf _ | Branch _), (Leaf _ | Branch _) ->
        shared (Branch {digest = mix (mix (mix prefix bit) (digest zero)) (digest one); prefix; bit; zero; one})

  let rebuild node prefix bit zero one = match node with
    | Branch b when b.zero == zero && b.one == one -> node
    | Empty | Leaf _ | Branch _ -> branch prefix bit zero one

  (* A hash is never negative, so branching bits compare as integers. *)
  let hash (name : string) = Hashtbl.hash name

  let below hash prefix bit = hash land (bit - 1) = prefix

  (* Two trees whose prefixes disagree, under a new branch. *)
  let join left_prefix left right_prefix right =
    let differing = left_prefix lxor right_prefix in
    let bit = differing land (- differing) in
    let prefix = left_prefix land (bit - 1) in
    if left_prefix land bit = 0 then branch prefix bit left right else branch prefix bit right left

  let rec merge_entries combine left right = match left, right with
    | [], entries | entries, [] -> entries
    | ((name, value) as entry) :: rest, ((name', value') as entry') :: rest' ->
        match String.compare name name' with
        | 0 ->
            let entry = if Value.same value value' then entry else (name, combine name value value') in
            entry :: merge_entries combine rest rest'
        | order when order < 0 -> entry :: merge_entries combine rest right
        | _ -> entry' :: merge_entries combine left rest'

  let rec union combine left right =
    if left == right then left
    else match left, right with
      | Empty, other | other, Empty -> other
      | Leaf l, Leaf m ->
          if l.hash = m.hash then leaf l.hash (merge_entries combine l.entries m.entries) else join l.hash left m.hash right
      | Leaf l, Branch b ->
          if not (below l.hash b.prefix b.bit) then join l.hash left b.prefix right
          else if l.hash land b.bit = 0 then rebuild right b.prefix b.bit (union combine left b.zero) b.one
          else rebuild right b.prefix b.bit b.zero (union combine left b.one)
      | Branch b, Leaf m ->
          if not (below m.hash b.prefix b.bit) then join b.prefix left m.hash right
          else if m.hash land b.bit = 0 then rebuild left b.prefix b.bit (union combine b.zero right) b.one
          else rebuild left b.prefix b.bit b.zero (union combine b.one right)
      | Branch b, Branch c ->
          if b.bit = c.bit && b.prefix = c.prefix then
            rebuild left b.prefix b.bit (union combine b.zero c.zero) (union combine b.one c.one)
          else if b.bit < c.bit && below c.prefix b.prefix b.bit then
            if c.prefix land b.bit = 0 then rebuild left b.prefix b.bit (union combine b.zero right) b.one
            else rebuild left b.prefix b.bit b.zero (union combine b.one right)
          else if b.bit > c.bit && below b.prefix c.prefix c.bit then
            if b.prefix land c.bit = 0 then rebuild right c.prefix c.bit (union combine left c.zero) c.one
            else rebuild right c.prefix c.bit c.zero (union combine left c.one)
          else join b.prefix left c.prefix right

  let add name value table = union (fun _ _ added -> added) table (leaf (hash name) [name, value])

  let find_opt name table =
    let hash = hash name in
    let rec find = function
      | Empty -> None
      | Leaf l -> if l.hash = hash then List.assoc_opt name l.entries else None
      | Branch b -> if below hash b.prefix b.bit then find (if hash land b.bit = 0 then b.zero else b.one) else None in
    find table

  let mem name table = Option.is_some (find_opt name table)

  let rec filter keep table = match table with
    | Empty -> table
    | Leaf l ->
        let kept = List.filter (fun (name, value) -> keep name value) l.entries in
        if List.compare_lengths kept l.entries = 0 then table else leaf l.hash kept
    | Branch b ->
        let zero = filter keep b.zero in
        rebuild table b.prefix b.bit zero (filter keep b.one)

  let rec fold f table result = match table with
    | Empty -> result
    | Leaf l -> List.fold_left (fun result (name, value) -> f name value result) result l.entries
    | Branch b -> fold f b.one (fold f b.zero result)

  let revise entries table =
    let wanted = Hashtbl.create 64 in
    List.iter (fun (name, value) -> Hashtbl.replace wanted name value) entries;
    let holds name value table = match find_opt name table with Some held -> Value.same held value | None -> false in
    let kept = filter (fun name _ -> Hashtbl.mem wanted name) table in
    Hashtbl.fold (fun name value table -> if holds name value table then table else add name value table) wanted kept

  let bindings table =
    List.sort (fun (left, _) (right, _) -> String.compare left right)
      (fold (fun name value entries -> (name, value) :: entries) table [])
end
