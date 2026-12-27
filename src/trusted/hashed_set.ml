(** Hash-consed little-endian Patricia trees over the hashes of their
    elements.  A leaf holds every element of the set with its hash, sorted
    by the elements' order; a branch splits the hashes below it at the
    lowest bit in which they differ, above the [prefix] they share.  A
    branch has two non-empty children, so a set of hashes has one shape,
    and every field of a node, its digest included, is determined by the
    elements below it.

    The hash-consing table compares the children of a branch physically.
    That is sound, since it only decides which of two equal nodes is kept,
    and children that are equal without being physically so, built in
    another domain or before an entry was collected, merely go unshared.
    Every operation below compares by content wherever physical equality
    fails, so sharing only ever saves time. *)

[@@@warning "+4"]

module type Element = sig
  type t

  val compare : t -> t -> int

  val hash : t -> int

  val check : t -> t -> unit
end

module type S = sig
  type elt

  type t

  val empty : t

  val digest : t -> int

  val is_empty : t -> bool

  val singleton : elt -> t

  val mem : elt -> t -> bool

  val add : elt -> t -> t

  val remove : elt -> t -> t

  val union : t -> t -> t

  val subset : t -> t -> bool

  val equal : t -> t -> bool

  val difference : t -> t -> elt list

  val fold : (elt -> 'a -> 'a) -> t -> 'a -> 'a

  val exists : (elt -> bool) -> t -> bool

  val elements : t -> elt list

  val of_list : elt list -> t
end

module Make (E : Element) = struct
  type elt = E.t

  type t =
    | Empty
    | Leaf of { digest : int; hash : int; elements : E.t list }
    | Branch of { digest : int; prefix : int; bit : int; zero : t; one : t }

  let digest = function Empty -> 0 | Leaf { digest; _ } | Branch { digest; _ } -> digest

  let mix acc value = (acc * 65599 + value) land max_int

  let same_elements = List.equal (fun a b -> E.compare a b = 0)

  module Nodes = Weak.Make (struct
    type nonrec t = t
    let equal left right =
      match left, right with
      | Leaf l, Leaf m -> l.hash = m.hash && same_elements l.elements m.elements
      | Branch b, Branch c -> b.prefix = c.prefix && b.bit = c.bit && b.zero == c.zero && b.one == c.one
      | (Empty | Leaf _ | Branch _), _ -> false
    let hash = digest
  end)

  (* Local to the domain, so never accessed concurrently. An operation
     reads it once and passes it to every node it builds. *)
  let domain_nodes = Domain.DLS.new_key (fun () -> Nodes.create 4096)

  let leaf nodes hash elements =
    let digest = mix (mix 1 hash) (List.length elements) in
    Nodes.merge nodes (Leaf { digest; hash; elements })

  let branch nodes prefix bit zero one =
    match zero, one with
    | Empty, t | t, Empty -> t
    | (Leaf _ | Branch _), _ ->
        let digest = mix (mix (mix prefix bit) (digest zero)) (digest one) in
        Nodes.merge nodes (Branch { digest; prefix; bit; zero; one })

  let empty = Empty

  let is_empty = function Empty -> true | Leaf _ | Branch _ -> false

  (* The prefix tree orders branching bits as integers, which a key with
     the sign bit set would break: only a hash's non-negative bits key. *)
  let key element = E.hash element land max_int

  let singleton_in nodes element = leaf nodes (key element) [ element ]

  let singleton element = singleton_in (Domain.DLS.get domain_nodes) element

  let zero_bit k m = k land m = 0

  let mask k m = k land (m - 1)

  let match_prefix k p m = mask k m = p

  let branching_bit p0 p1 = let x = p0 lxor p1 in x land (-x)

  (** Two trees whose prefixes disagree, under a new branch. *)
  let join nodes p0 t0 p1 t1 =
    let m = branching_bit p0 p1 in
    if zero_bit p0 m then branch nodes (mask p0 m) m t0 t1 else branch nodes (mask p0 m) m t1 t0

  (** Merge sorted element lists of one hash, checking each pair of
      distinct elements from the two that the merge compares; those are
      the pairs that end up adjacent. *)
  let rec merge_elements left right =
    match left, right with
    | [], elements | elements, [] -> elements
    | l :: ls, r :: rs ->
        let c = E.compare l r in
        if c = 0 then l :: merge_elements ls rs
        else (
          E.check l r;
          if c < 0 then l :: merge_elements ls right else r :: merge_elements left rs)

  let rec elements_subset left right =
    match left, right with
    | [], _ -> true
    | _ :: _, [] -> false
    | l :: ls, r :: rs ->
        let c = E.compare l r in
        if c = 0 then elements_subset ls rs else c > 0 && elements_subset left rs

  let rec equal s t =
    s == t ||
    match s, t with
    | Empty, Empty -> true
    | Leaf l, Leaf m -> l.digest = m.digest && l.hash = m.hash && same_elements l.elements m.elements
    | Branch b, Branch c ->
        b.digest = c.digest && b.bit = c.bit && b.prefix = c.prefix && equal b.zero c.zero && equal b.one c.one
    | (Empty | Leaf _ | Branch _), _ -> false

  (** A branch rebuilt with new children, or the original where they are unchanged. *)
  let rebuild nodes node prefix bit zero one =
    match node with
    | Branch b when b.zero == zero && b.one == one -> node
    | Empty | Leaf _ | Branch _ -> branch nodes prefix bit zero one

  (** [insert_leaf ~left l t] is the union of the leaf [l] and the tree [t],
      which is [l] or [t] itself where that contains the other.  Where the
      two have the same elements, it is the left argument of {!union}: [l]
      if [left] holds, and otherwise [t].  Below a branch of [t] the union
      is never [l], so a leaf there with the elements of [l] is kept, and
      the branch with it, as it must be where [t] contains [l] without
      sharing its leaf. *)
  let rec insert_leaf nodes ~left l t =
    match l with
    | Leaf { digest; hash; elements } -> (
        match t with
        | Empty -> l
        | Leaf m when m.hash = hash && m.digest = digest && same_elements elements m.elements -> if left then l else t
        | Leaf m when m.hash = hash ->
            let merged = if left then merge_elements elements m.elements else merge_elements m.elements elements in
            let length = List.length merged in
            let contains_l = length = List.length m.elements and contains_t = length = List.length elements in
            if contains_l && contains_t then (if left then l else t)
            else if contains_l then t
            else if contains_t then l
            else leaf nodes hash merged
        | Leaf m -> join nodes hash l m.hash t
        | Branch b ->
            if match_prefix hash b.prefix b.bit then
              if zero_bit hash b.bit then rebuild nodes t b.prefix b.bit (insert_leaf nodes ~left:false l b.zero) b.one
              else rebuild nodes t b.prefix b.bit b.zero (insert_leaf nodes ~left:false l b.one)
            else join nodes hash l b.prefix t)
    | Empty | Branch _ -> invalid_arg "Hashed_set.insert_leaf"

  let rec union_in nodes s t =
    if s == t then s
    else
      match s, t with
      | Empty, t | t, Empty -> t
      | Leaf _, _ -> insert_leaf nodes ~left:true s t
      | _, Leaf _ -> insert_leaf nodes ~left:false t s
      | Branch b, Branch c ->
          (* Equal trees built apart, in two domains, are not shared; their
             union is the first, as it is of equal trees that are. *)
          if b.digest = c.digest && equal s t then s
          else if b.bit = c.bit && b.prefix = c.prefix then
            let zero = union_in nodes b.zero c.zero and one = union_in nodes b.one c.one in
            (* A half is the second's where the union of the halves is the
               second half, or is the first half and equal to the second, as
               halves built apart are without being shared. *)
            let second half first other = half == other || (half == first && equal first other) in
            if not (zero == b.zero && one == b.one) && second zero b.zero c.zero && second one b.one c.one then t
            else rebuild nodes s b.prefix b.bit zero one
          else if b.bit < c.bit && match_prefix c.prefix b.prefix b.bit then
            if zero_bit c.prefix b.bit then rebuild nodes s b.prefix b.bit (union_in nodes b.zero t) b.one
            else rebuild nodes s b.prefix b.bit b.zero (union_in nodes b.one t)
          else if b.bit > c.bit && match_prefix b.prefix c.prefix c.bit then
            (* The union is never [s], which lies in one half of [t], so a
               half of [t] with the elements of [s] is kept, and [t] with it. *)
            if zero_bit b.prefix c.bit then rebuild nodes t c.prefix c.bit (union_in nodes c.zero s) c.one
            else rebuild nodes t c.prefix c.bit c.zero (union_in nodes c.one s)
          else join nodes b.prefix s c.prefix t

  let union s t =
    match s, t with
    | Empty, t | t, Empty -> t
    | (Leaf _ | Branch _), _ -> if s == t then s else union_in (Domain.DLS.get domain_nodes) s t

  let add element t =
    let nodes = Domain.DLS.get domain_nodes in
    union_in nodes t (singleton_in nodes element)

  let rec find_leaf hash t =
    match t with
    | Empty -> None
    | Leaf l -> if l.hash = hash then Some l.elements else None
    | Branch b ->
        if not (match_prefix hash b.prefix b.bit) then None
        else find_leaf hash (if zero_bit hash b.bit then b.zero else b.one)

  let mem element t =
    match find_leaf (key element) t with
    | Some elements -> List.exists (fun other -> E.compare element other = 0) elements
    | None -> false

  let remove element t =
    let hash = key element and nodes = Domain.DLS.get domain_nodes in
    let rec remove t =
      match t with
      | Empty -> t
      | Leaf l ->
          if l.hash <> hash then t
          else (
            match List.filter (fun other -> E.compare element other <> 0) l.elements with
            | [] -> Empty
            | kept when List.compare_lengths kept l.elements = 0 -> t
            | kept -> leaf nodes hash kept)
      | Branch b ->
          if not (match_prefix hash b.prefix b.bit) then t
          else if zero_bit hash b.bit then rebuild nodes t b.prefix b.bit (remove b.zero) b.one
          else rebuild nodes t b.prefix b.bit b.zero (remove b.one) in
    remove t

  let rec subset s t =
    s == t ||
    match s, t with
    | Empty, _ -> true
    | _, Empty -> false
    | Leaf l, _ -> (match find_leaf l.hash t with Some elements -> elements_subset l.elements elements | None -> false)
    | Branch _, Leaf _ -> false
    | Branch b, Branch c ->
        if b.bit = c.bit && b.prefix = c.prefix then subset b.zero c.zero && subset b.one c.one
        else if b.bit > c.bit && match_prefix b.prefix c.prefix c.bit then
          subset s (if zero_bit b.prefix c.bit then c.zero else c.one)
        else false

  let rec fold f t acc =
    match t with
    | Empty -> acc
    | Leaf l -> List.fold_left (fun acc element -> f element acc) acc l.elements
    | Branch b -> fold f b.one (fold f b.zero acc)

  let rec exists f t =
    match t with
    | Empty -> false
    | Leaf l -> List.exists f l.elements
    | Branch b -> exists f b.zero || exists f b.one

  (** Every element of a tree, prepended to [acc]. *)
  let rec all t acc =
    match t with
    | Empty -> acc
    | Leaf l -> l.elements @ acc
    | Branch b -> all b.zero (all b.one acc)

  let elements t = List.sort E.compare (all t [])

  let of_list elements =
    let nodes = Domain.DLS.get domain_nodes in
    List.fold_left (fun t element -> union_in nodes t (singleton_in nodes element)) Empty elements

  (** The elements of [s] missing from [t], prepended to [acc].  The shapes
      are those of {!union}: a branch of one tree either has the same prefix
      and bit as the other's, contains it in one half, lies in one of its
      halves, or is disjoint from it. *)
  let rec difference_into s t acc =
    if s == t then acc
    else
      match s, t with
      | Empty, _ -> acc
      | _, Empty -> all s acc
      | Leaf l, _ -> (
          match find_leaf l.hash t with
          | None -> l.elements @ acc
          | Some present -> List.filter (fun element -> not (elements_subset [ element ] present)) l.elements @ acc)
      | Branch b, Leaf m ->
          if not (match_prefix m.hash b.prefix b.bit) then all s acc
          else if zero_bit m.hash b.bit then difference_into b.zero t (all b.one acc)
          else all b.zero (difference_into b.one t acc)
      | Branch b, Branch c ->
          if b.bit = c.bit && b.prefix = c.prefix then difference_into b.zero c.zero (difference_into b.one c.one acc)
          else if b.bit < c.bit && match_prefix c.prefix b.prefix b.bit then
            if zero_bit c.prefix b.bit then difference_into b.zero t (all b.one acc)
            else all b.zero (difference_into b.one t acc)
          else if b.bit > c.bit && match_prefix b.prefix c.prefix c.bit then
            difference_into s (if zero_bit b.prefix c.bit then c.zero else c.one) acc
          else all s acc

  let difference s t = difference_into s t []
end
