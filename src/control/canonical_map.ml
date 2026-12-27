[@@@warning "+4"]

(** A branch holds the keys whose indices agree with [prefix] above [bit],
    a power of two, and differ at [bit]: those with [bit] clear on the left.
    Its [prefix] has [bit] and every lower bit clear. No branch is empty or
    holds a single key, so the keys alone fix the trie. *)
module Make (Key : sig type t val index : t -> int end) = struct
  type key = Key.t
  type 'a t =
    | Empty
    | Leaf of {index : int; key : key; value : 'a}
    | Branch of {prefix : int; bit : int; left : 'a t; right : 'a t}

  let empty = Empty
  let is_empty = function Empty -> true | Leaf _ | Branch _ -> false

  let index key =
    let index = Key.index key in
    if index < 0 then invalid_arg "Canonical_map: a key has a negative index";
    index

  (* The highest set bit of a positive integer. *)
  let highest_bit bits =
    let bits = bits lor (bits lsr 1) in
    let bits = bits lor (bits lsr 2) in
    let bits = bits lor (bits lsr 4) in
    let bits = bits lor (bits lsr 8) in
    let bits = bits lor (bits lsr 16) in
    let bits = bits lor (bits lsr 32) in
    bits land lnot (bits lsr 1)

  (* The bits of [index] above [bit]. Indices are nonnegative, so where
     [bit] is the highest bit of an [int], doubling it wraps to [min_int]
     and the mask clears every bit, as it should. *)
  let mask index bit = index land lnot ((2 * bit) - 1)
  let matches index ~prefix ~bit = mask index bit = prefix
  let clear index bit = index land bit = 0

  (* A branch over two nonempty tries whose keys' indices agree with [first]
     and [second] above the bits at which each trie's own keys differ, the
     two differing above those bits. *)
  let branch first first_trie second second_trie =
    let bit = highest_bit (first lxor second) in
    let prefix = mask first bit in
    if clear first bit then Branch {prefix; bit; left = first_trie; right = second_trie}
    else Branch {prefix; bit; left = second_trie; right = first_trie}

  let rec find_index index = function
    | Empty -> None
    | Leaf leaf -> if leaf.index = index then Some leaf.value else None
    | Branch node ->
        if not (matches index ~prefix:node.prefix ~bit:node.bit) then None
        else find_index index (if clear index node.bit then node.left else node.right)

  let find_opt key trie = find_index (index key) trie

  let rec fold f trie initial = match trie with
    | Empty -> initial
    | Leaf leaf -> f leaf.key leaf.value initial
    | Branch node -> fold f node.right (fold f node.left initial)

  (* Two leaves at one index, the first from the union's left side. The
     combined value is taken from the leaf of the side [into] which the other
     is put, where it is that leaf's, so that the union keeps that side's
     trie itself if nothing else changes. *)
  let combine_leaves combine ~into left right = match left, right with
    | Leaf held, Leaf added ->
        let value = combine held.key held.value added.value in
        (match into with
         | `Left -> if value == held.value then left else if value == added.value then right else Leaf {held with value}
         | `Right -> if value == added.value then right else if value == held.value then left else Leaf {held with value})
    | (Empty | Branch _), _ | _, (Empty | Branch _) -> assert false

  (* [added], a leaf of index [added_index], put into [trie], which is the
     union's side [into], combined with [trie]'s leaf at that index if it has
     one. A subtree left unchanged is kept, so a trie that holds the binding
     put already is returned itself. *)
  let rec insert combine ~into added added_index trie = match trie with
    | Empty -> added
    | Leaf held when held.index = added_index ->
        (match into with
         | `Left -> combine_leaves combine ~into trie added
         | `Right -> combine_leaves combine ~into added trie)
    | Leaf held -> branch added_index added held.index trie
    | Branch node ->
        if not (matches added_index ~prefix:node.prefix ~bit:node.bit) then branch added_index added node.prefix trie
        else if clear added_index node.bit then
          let left = insert combine ~into added added_index node.left in
          if left == node.left then trie else Branch {node with left}
        else
          let right = insert combine ~into added added_index node.right in
          if right == node.right then trie else Branch {node with right}

  let replace _ _ value = value

  let add key value trie =
    let index = index key in
    insert replace ~into:`Left (Leaf {index; key; value}) index trie

  let union combine left right =
    let rec join left right =
      if left == right then left
      else match left, right with
        | Empty, trie | trie, Empty -> trie
        | _, Leaf leaf -> insert combine ~into:`Left right leaf.index left
        | Leaf leaf, _ -> insert combine ~into:`Right left leaf.index right
        | Branch first, Branch second ->
            if first.bit = second.bit && first.prefix = second.prefix then
              let lower = join first.left second.left in
              let upper = join first.right second.right in
              if lower == first.left && upper == first.right then left
              else if lower == second.left && upper == second.right then right
              else Branch {first with left = lower; right = upper}
            else if first.bit > second.bit && matches second.prefix ~prefix:first.prefix ~bit:first.bit then
              if clear second.prefix first.bit then
                let lower = join first.left right in
                if lower == first.left then left else Branch {first with left = lower}
              else
                let upper = join first.right right in
                if upper == first.right then left else Branch {first with right = upper}
            else if second.bit > first.bit && matches first.prefix ~prefix:second.prefix ~bit:second.bit then
              if clear first.prefix second.bit then
                let lower = join left second.left in
                if lower == second.left then right else Branch {second with left = lower}
              else
                let upper = join left second.right in
                if upper == second.right then right else Branch {second with right = upper}
            else branch first.prefix left second.prefix right in
    join left right

  let includes holds large small =
    let rec visit large small = large == small || match large, small with
      | _, Empty -> true
      | Empty, (Leaf _ | Branch _) -> false
      | _, Leaf leaf ->
          (match find_index leaf.index large with
           | Some held -> holds leaf.key held leaf.value
           | None -> false)
      (* A branch holds at least two keys. *)
      | Leaf _, Branch _ -> false
      | Branch outer, Branch inner ->
          if outer.bit = inner.bit && outer.prefix = inner.prefix then
            visit outer.left inner.left && visit outer.right inner.right
          else
            outer.bit > inner.bit && matches inner.prefix ~prefix:outer.prefix ~bit:outer.bit
            && visit (if clear inner.prefix outer.bit then outer.left else outer.right) small in
    visit large small
end
