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

  let rec take_first = function
    | Empty -> raise Not_found
    | Node {left = Empty; key; value; right; _} -> key, value, right
    | Node current ->
        let key, value, left = take_first current.left in
        key, value, balance left current.key current.value current.right

  let concat left right = match left, right with
    | Empty, tree | tree, Empty -> tree
    | Node _, Node _ -> let key, value, right = take_first right in join left key value right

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

  (* Whether the union of [large] with [small] is [large] itself: each entry
     of [small] is in [large], and [combine] keeps [large]'s value, taking
     the two in [order]. Only lookups, which allocate nothing. *)
  let rec absorbs combine ~order large small = match small with
    | Empty -> true
    | Node _ when large == small -> true
    | Node current ->
        (match find_opt current.key large with
         | None -> false
         | Some held ->
             (* A conflict, which [combine] refuses by raising whatever its
                caller handles as a refusal, is left to the union, to refuse
                as it would.  Control exceptions are not refusals. *)
             match (match order with
                 | `Large_first -> combine current.key held current.value
                 | `Small_first -> combine current.key current.value held) with
             | Some value -> value == held
             | None -> false
             | exception error when not (Control_exception.is_control error) -> false)
        && absorbs combine ~order large current.left && absorbs combine ~order large current.right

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
