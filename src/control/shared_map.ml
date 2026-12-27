[@@@warning "+4"]

(** AVL nodes keep only children, never the versions they replaced. A node's
    serial is a cache key, unrelated to declaration or theorem identity. *)
module Make (Key : Map.OrderedType) = struct
  type key = Key.t
  type 'a t = Empty | Node of {
      left : 'a t; key : key; value : 'a; right : 'a t; height : int; serial : int;
    }

  (* Serials are unique and positive. Each domain takes them from the shared
     counter a block at a time, so that domains building maps at once do not
     all contend for one counter at every node. *)
  let block = 1024
  let serials = Atomic.make 0
  let reserved = Domain.DLS.new_key (fun () -> ref 0, ref 0)

  let fresh_serial () =
    let next, limit = Domain.DLS.get reserved in
    if !next = !limit then (
      let start = Atomic.fetch_and_add serials block in
      next := start; limit := start + block);
    incr next;
    !next

  let empty = Empty
  let is_empty = function Empty -> true | Node _ -> false
  let height = function Empty -> 0 | Node node -> node.height
  let hash = function Empty -> 0 | Node node -> node.serial

  let node left key value right =
    Node {left; key; value; right; height = 1 + max (height left) (height right); serial = fresh_serial ()}

  let balance left key value right =
    if height left > height right + 1 then
      match left with
      | Empty -> assert false
      | Node l when height l.left >= height l.right ->
          node l.left l.key l.value (node l.right key value right)
      | Node l ->
          (match l.right with
           | Empty -> assert false
           | Node middle -> node (node l.left l.key l.value middle.left)
               middle.key middle.value (node middle.right key value right))
    else if height right > height left + 1 then
      match right with
      | Empty -> assert false
      | Node r when height r.right >= height r.left ->
          node (node left key value r.left) r.key r.value r.right
      | Node r ->
          (match r.left with
           | Empty -> assert false
           | Node middle -> node (node left key value middle.left)
               middle.key middle.value (node middle.right r.key r.value r.right))
    else node left key value right

  let rec add key value = function
    | Empty -> node Empty key value Empty
    | Node current as tree ->
        let order = Key.compare key current.key in
        if order = 0 then
          if value == current.value then tree else node current.left key value current.right
        else if order < 0 then
          let left = add key value current.left in
          if left == current.left then tree else balance left current.key current.value current.right
        else
          let right = add key value current.right in
          if right == current.right then tree else balance current.left current.key current.value right

  let rec find_opt key = function
    | Empty -> None
    | Node current ->
        let order = Key.compare key current.key in
        if order = 0 then Some current.value
        else find_opt key (if order < 0 then current.left else current.right)

  let find key tree = match find_opt key tree with Some value -> value | None -> raise Not_found
  let mem key tree = Option.is_some (find_opt key tree)

  let rec fold f tree initial = match tree with
    | Empty -> initial
    | Node current -> fold f current.right (f current.key current.value (fold f current.left initial))

  let iter f tree = fold (fun key value () -> f key value) tree ()
  let rec exists f = function
    | Empty -> false
    | Node current -> exists f current.left || f current.key current.value || exists f current.right
  let for_all f tree = not (exists (fun key value -> not (f key value)) tree)

  (* The least key, in key order, at which [holds] is true, which is
     monotone in the key: its subtree is searched only where it can be. *)
  let find_first_opt holds tree =
    let rec search found = function
      | Empty -> found
      | Node current ->
          if holds current.key then search (Some (current.key, current.value)) current.left
          else search found current.right in
    search None tree
  let bindings tree = List.rev (fold (fun key value found -> (key, value) :: found) tree [])
  let of_seq entries = Seq.fold_left (fun tree (key, value) -> add key value tree) empty entries

  (* Unlike an insertion's balancing step, joining may meet arbitrary heights. *)
  let rec join left key value right =
    if height left > height right + 1 then
      match left with
      | Empty -> assert false
      | Node current -> balance current.left current.key current.value (join current.right key value right)
    else if height right > height left + 1 then
      match right with
      | Empty -> assert false
      | Node current -> balance (join left key value current.left) current.key current.value current.right
    else node left key value right

  let rec remove key = function
    | Empty -> Empty
    | Node current as tree ->
        let order = Key.compare key current.key in
        if order = 0 then concat current.left current.right
        else if order < 0 then
          let left = remove key current.left in
          if left == current.left then tree else balance left current.key current.value current.right
        else
          let right = remove key current.right in
          if right == current.right then tree else balance current.left current.key current.value right

  and take_first = function
    | Empty -> raise Not_found
    | Node {left = Empty; key; value; right; _} -> key, value, right
    | Node current ->
        let key, value, left = take_first current.left in
        key, value, balance left current.key current.value current.right

  and concat left right = match left, right with
    | Empty, tree | tree, Empty -> tree
    | Node _, Node _ -> let key, value, right = take_first right in join left key value right

  let update key change tree =
    let held = find_opt key tree in
    match change held, held with
    | None, None -> tree
    | None, Some _ -> remove key tree
    | Some value, _ -> add key value tree

  let rec map f = function
    | Empty -> Empty
    | Node current ->
        let left = map f current.left in
        let value = f current.value in
        let right = map f current.right in
        Node {left; key = current.key; value; right; height = current.height; serial = fresh_serial ()}

  let rec split key = function
    | Empty -> Empty, None, Empty
    | Node current ->
        let order = Key.compare key current.key in
        if order = 0 then current.left, Some current.value, current.right
        else if order < 0 then
          let left, value, rest = split key current.left in
          left, value, join rest current.key current.value current.right
        else
          let rest, value, right = split key current.right in
          join current.left current.key current.value rest, value, right

  (* The least subtree of [tree] that holds every key of [tree] strictly
     between the keys of the bounding nodes, an empty bound being none. The
     bounds are nodes, not keys, so that narrowing allocates nothing. *)
  let rec narrow lower upper tree = match tree with
    | Empty -> tree
    | Node current ->
        let beyond bound order = match bound with Node bound -> order (Key.compare current.key bound.key) | Empty -> false in
        if beyond lower (fun order -> order <= 0) then narrow lower upper current.right
        else if beyond upper (fun order -> order >= 0) then narrow lower upper current.left
        else tree

  (* Whether every key of [small] is in [large] with a value [holds] accepts.
     Each subtree of [small] is compared with the least subtree of [large]
     that holds every key of [large] in its range, the bounds its ancestors'
     keys set, so a subtree the two share physically, as where one map was
     built from the other, is passed over unvisited, and each lookup starts
     from that subtree rather than from the root. *)
  let includes holds large small =
    let rec visit large small lower upper = match small with
      | Empty -> true
      | Node current ->
          let large = narrow lower upper large in
          large == small
          || (match find_opt current.key large with
              | None -> false
              | Some held -> holds current.key held current.value)
             && visit large current.left lower small
             && visit large current.right small upper in
    visit large small Empty Empty

  (* Whether the union of [large] with [small] is [large] itself: each entry
     of [small] is in [large], and [combine] keeps [large]'s value, taking
     the two in [order]. Only lookups, which allocate nothing. *)
  let absorbs combine ~order large small =
    includes (fun key held value ->
        (* A conflict, which [combine] refuses by raising whatever its
           caller handles as a refusal, is left to the union, to refuse as
           it would.  Control exceptions are not refusals. *)
        match (match order with
            | `Large_first -> combine key held value
            | `Small_first -> combine key value held) with
        | Some value -> value == held
        | None -> false
        | exception error when not (Control_exception.is_control error) -> false) large small

  (* A node whose children and value come out of the union unchanged is kept,
     so a subtree the right side adds nothing to, or holds physically itself,
     stays shared with the left side rather than being copied. A tree joined
     with itself is that tree, at no cost, since [combine] keeps a value
     joined with itself. *)
  let rec join_trees combine left right = match left, right with
    | Empty, tree | tree, Empty -> tree
    | Node _, Node _ when left == right -> left
    | Node current, Node _ ->
        let below, overlap, above = split current.key right in
        let lower = join_trees combine current.left below and upper = join_trees combine current.right above in
        let value = match overlap with
          | None -> Some current.value
          | Some value -> combine current.key current.value value in
        match value with
        | None -> concat lower upper
        | Some value when value == current.value && lower == current.left && upper == current.right -> left
        | Some value -> join lower current.key value upper

  (* Splitting the right side at every node of the left builds the right
     side's pieces afresh, all of them garbage when the left already holds
     it, as an import join meets maps one of which contains the other; such
     a union is decided by lookups first, which build nothing. *)
  let union combine left right =
    if absorbs combine ~order:`Large_first left right then left
    else if absorbs combine ~order:`Small_first right left then right
    else join_trees combine left right

  (* Splitting [right] at a node of [left] whose key is [right]'s root
     returns [right]'s children themselves, so where [left] was built from
     [right] by insertions the two are compared down the same subtrees, and
     each subtree they share is dropped whole, unvisited. *)
  let rec difference left right = match left, right with
    | Empty, _ -> Empty
    | _, Empty -> left
    | Node _, Node _ when left == right -> Empty
    | Node current, Node _ ->
        let below, present, above = split current.key right in
        let lower = difference current.left below and upper = difference current.right above in
        if Option.is_some present then concat lower upper
        else if lower == current.left && upper == current.right then left
        else join lower current.key current.value upper

  (* Compared down the same subtrees as {!difference}, in key order. *)
  let fold_changes f left right initial =
    let rec visit left right found = match left, right with
      | Empty, Empty -> found
      | Empty, Node _ -> fold (fun key value found -> f key None (Some value) found) right found
      | Node _, Empty -> fold (fun key value found -> f key (Some value) None found) left found
      | Node _, Node _ when left == right -> found
      | Node current, Node _ ->
          let below, present, above = split current.key right in
          let found = visit current.left below found in
          let found = match present with
            | Some held when held == current.value -> found
            | Some _ | None -> f current.key (Some current.value) present found in
          visit current.right above found in
    visit left right initial

  let rec filter predicate = function
    | Empty -> Empty
    | Node current as tree ->
        let left = filter predicate current.left in
        let keep = predicate current.key current.value in
        let right = filter predicate current.right in
        if not keep then concat left right
        else if left == current.left && right == current.right then tree
        else join left current.key current.value right

  let rec filter_map f = function
    | Empty -> Empty
    | Node current ->
        let left = filter_map f current.left in
        let value = f current.key current.value in
        let right = filter_map f current.right in
        match value with None -> concat left right | Some value -> join left current.key value right

  let map_shared f =
    let mapped = Hashtbl.create 64 in
    let rec map = function
      | Empty -> Empty
      | Node current as original ->
          match Hashtbl.find_opt mapped current.serial with
          | Some tree -> tree
          | None ->
              let left = map current.left in
              let value = f current.value in
              let right = map current.right in
              let tree = if left == current.left && value == current.value && right == current.right
                then original else node left current.key value right in
              Hashtbl.add mapped current.serial tree;
              tree in
    map
end
