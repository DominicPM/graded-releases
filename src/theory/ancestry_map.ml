(** Hash-consed big-endian Patricia trees over interned theory names. A
    branch splits the keys below it at the highest bit in which they
    differ, below the [prefix] they share, and has two non-empty children,
    so a set of keys has one shape. Every field of a node, its digest
    included, is determined by the bindings below it, the values
    physically.

    The hash-consing table compares the children of a branch and the value
    of a leaf physically. That only decides which of two equal nodes is
    kept, and nodes that are equal without being physically so, built
    before an entry was collected, merely go unshared:
    every operation below compares keys by content wherever physical
    equality fails. *)

[@@@warning "+4"]

let names : (string, int) Hashtbl.t = Hashtbl.create 4096

let names_lock = Mutex.create ()

let intern name =
  Mutex.protect names_lock (fun () ->
      match Hashtbl.find_opt names name with
      | Some key -> key
      | None ->
          let key = Hashtbl.length names in
          Hashtbl.add names name key;
          key)

let interned name = Mutex.protect names_lock (fun () -> Hashtbl.find_opt names name)

type 'value t =
  | Empty
  | Leaf of { digest : int; key : int; value : 'value }
  | Branch of { digest : int; prefix : int; bit : int; zero : 'value t; one : 'value t }

module type S = sig
  type value

  type nonrec t = value t

  val empty : t

  val singleton : int -> value -> t

  val find_opt : int -> t -> value option

  val mem : int -> t -> bool

  val union : (value -> value -> unit) -> t -> t -> t

  val cardinal : t -> int

  val fold : (int -> value -> 'a -> 'a) -> t -> 'a -> 'a
end

module Make (Value : sig type t end) = struct
  type value = Value.t

  type nonrec t = value t

  let digest = function Empty -> 0 | Leaf { digest; _ } | Branch { digest; _ } -> digest

  let mix acc value = (acc * 65599 + value) land max_int

  module Nodes = Weak.Make (struct
    type nonrec t = t
    let equal left right =
      match left, right with
      | Leaf l, Leaf m -> l.key = m.key && l.value == m.value
      | Branch b, Branch c -> b.prefix = c.prefix && b.bit = c.bit && b.zero == c.zero && b.one == c.one
      | (Empty | Leaf _ | Branch _), _ -> false
    let hash = digest
  end)

  (* Shared by every domain, in shards by digest, each under its own lock,
     so that domains building nodes at once rarely wait for each other. *)
  let shards = 64

  let tables = Array.init shards (fun _ -> Nodes.create 256, Mutex.create ())

  let merge node =
    let table, lock = tables.(digest node land (shards - 1)) in
    Mutex.protect lock (fun () -> Nodes.merge table node)

  (* A leaf's digest is its key's: values have no hash, and two checks of
     one theory rarely meet. *)
  let leaf key value = merge (Leaf { digest = mix 1 key; key; value })

  let branch prefix bit zero one =
    let digest = mix (mix (mix prefix bit) (digest zero)) (digest one) in
    merge (Branch { digest; prefix; bit; zero; one })

  let empty = Empty

  let singleton key value = leaf key value

  let zero_bit k m = k land m = 0

  let mask k m = k land lnot (2 * m - 1)

  let match_prefix k p m = mask k m = p

  let rec highest_bit x = let rest = x land (x - 1) in if rest = 0 then x else highest_bit rest

  (** Two trees whose prefixes disagree, under a new branch. *)
  let join p0 t0 p1 t1 =
    let m = highest_bit (p0 lxor p1) in
    if zero_bit p0 m then branch (mask p0 m) m t0 t1 else branch (mask p0 m) m t1 t0

  let rec find_opt key = function
    | Empty -> None
    | Leaf l -> if l.key = key then Some l.value else None
    | Branch b ->
        if match_prefix key b.prefix b.bit then find_opt key (if zero_bit key b.bit then b.zero else b.one) else None

  let mem key map = Option.is_some (find_opt key map)

  (** A branch rebuilt with new children, or the original where they are unchanged. *)
  let rebuild node prefix bit zero one =
    match node with
    | Branch b when b.zero == zero && b.one == one -> node
    | Empty | Leaf _ | Branch _ -> branch prefix bit zero one

  (** The union of the leaf [l], binding [key] to [value], and the tree [t],
      with the value of [l] where [left] holds and otherwise [t]'s. *)
  let rec insert meet ~left l key value t =
    match t with
    | Empty -> l
    | Leaf m when m.key = key ->
        if m.value == value then (if left then l else t)
        else if left then (meet value m.value; l)
        else (meet m.value value; t)
    | Leaf m -> join key l m.key t
    | Branch b ->
        if match_prefix key b.prefix b.bit then
          if zero_bit key b.bit then rebuild t b.prefix b.bit (insert meet ~left l key value b.zero) b.one
          else rebuild t b.prefix b.bit b.zero (insert meet ~left l key value b.one)
        else join key l b.prefix t

  let rec union_in meet s t =
    if s == t then s
    else
      match s, t with
      | Empty, t -> t
      | s, Empty -> s
      | Leaf l, _ -> insert meet ~left:true s l.key l.value t
      | _, Leaf l -> insert meet ~left:false t l.key l.value s
      | Branch a, Branch b ->
          if a.bit = b.bit && a.prefix = b.prefix then
            let zero = union_in meet a.zero b.zero and one = union_in meet a.one b.one in
            if zero == a.zero && one == a.one then s
            else if zero == b.zero && one == b.one then t
            else branch a.prefix a.bit zero one
          else if a.bit > b.bit && match_prefix b.prefix a.prefix a.bit then
            if zero_bit b.prefix a.bit then rebuild s a.prefix a.bit (union_in meet a.zero t) a.one
            else rebuild s a.prefix a.bit a.zero (union_in meet a.one t)
          else if a.bit < b.bit && match_prefix a.prefix b.prefix b.bit then
            if zero_bit a.prefix b.bit then rebuild t b.prefix b.bit (union_in meet s b.zero) b.one
            else rebuild t b.prefix b.bit b.zero (union_in meet s b.one)
          else join a.prefix s b.prefix t

  let union meet s t = union_in meet s t

  let rec cardinal = function
    | Empty -> 0
    | Leaf _ -> 1
    | Branch b -> cardinal b.zero + cardinal b.one

  let rec fold f map acc =
    match map with
    | Empty -> acc
    | Leaf l -> f l.key l.value acc
    | Branch b -> fold f b.one (fold f b.zero acc)
end
