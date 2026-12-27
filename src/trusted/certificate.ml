(** Declaration certificates as sets of entries, each a declared name with
    the identity that declared it, kept as hash-consed Patricia trees over
    a hash of the name: see {!Hashed_set}.  Entries of one name share a
    leaf, so a union meets every two entries of one name and refuses those
    that differ. *)

[@@@warning "+4"]

type key = Type_name of string | Constant_name of string | Axiom_name of string

exception Conflict of key

let compare_key left right =
  match left, right with
  | Type_name a, Type_name b | Constant_name a, Constant_name b | Axiom_name a, Axiom_name b ->
      String.compare a b
  | Type_name _, _ -> -1
  | _, Type_name _ -> 1
  | Constant_name _, _ -> -1
  | _, Constant_name _ -> 1

(* A hash of the name's namespace, all of it before its last dot. *)
let namespace_hash name =
  let last = Option.value ~default:0 (String.rindex_opt name '.') in
  let hash = ref 0 in
  for index = 0 to last - 1 do hash := (!hash * 31 + Char.code name.[index]) land max_int done;
  !hash

(* The trees branch at the lowest bit in which hashes differ, so the
   namespace's hash, in the bits above the kind's, keeps the declarations of
   one namespace, such as a theory's, in one subtree, which every
   certificate holding just those of the namespace shares, and inclusion and
   union pass over. A name's hash depends on the name alone, so the entries
   of one name still meet in one leaf; the hash decides nothing else. *)
let hash_key key =
  let tag, name = match key with Type_name n -> 0, n | Constant_name n -> 1, n | Axiom_name n -> 2, n in
  (Hashtbl.hash name lsl 20) lor ((namespace_hash name land 0x3FFFF) lsl 2) lor tag

let describe = function
  | Type_name name -> "type " ^ name
  | Constant_name name -> "constant " ^ name
  | Axiom_name name -> "axiom " ^ name

(** Entries ordered by name and then identity, so the entries of one name
    are adjacent and a union compares every two of them that it would
    hold together. *)
module Entries = Hashed_set.Make (struct
  type t = key * int
  let compare (key, stamp) (key', stamp') = match compare_key key key' with 0 -> Int.compare stamp stamp' | c -> c
  let hash (key, _) = hash_key key
  let check (key, _) (key', _) = if compare_key key key' = 0 then raise (Conflict key)
end)

type t = Entries.t

let empty = Entries.empty

(* Every axiom entry ever made, newest first: the thirteen schemas of the
   initial signature, which is built once per process.  A certificate's axioms are
   those of these it holds, found without walking its other entries. *)
let axioms = Atomic.make []

let rec record_axiom name stamp =
  let known = Atomic.get axioms in
  if not (Atomic.compare_and_set axioms known ((name, stamp) :: known)) then record_axiom name stamp

let singleton key stamp =
  (match key with Axiom_name name -> record_axiom name stamp | Type_name _ | Constant_name _ -> ());
  Entries.singleton (key, stamp)

let union = Entries.union
let digest = Entries.digest

let subset = Entries.subset

let equal = Entries.equal

let difference s t = List.map fst (Entries.difference s t)

let axiom_dependencies certificate =
  List.filter_map (fun (name, stamp) -> if Entries.mem (Axiom_name name, stamp) certificate then Some name else None)
    (Atomic.get axioms)
  |> List.sort String.compare

(** The memo of unions: [ways] entries for each of [sets] sets, the entries
    of set [s] at [s * ways] onwards, most recently used first.

    Soundness does not depend on where an entry is kept: an entry is used
    only for the physically same ordered pair of certificates it records,
    and certificates are immutable, so its union is that pair's union
    whatever set or way holds it.  The set and the order within it decide
    only which pairs are still remembered.  A conflict is raised before an
    entry is made, so it is never remembered and is detected again. *)
module Memo = struct
  type entry = { left : t; right : t; union : t }

  type memo = { entries : entry array; sets : int }

  let ways = 4

  let unused = { left = empty; right = empty; union = empty }

  let create ~sets =
    if sets < 1 || sets land (sets - 1) <> 0 then invalid_arg "Certificate.Memo.create";
    { entries = Array.make (sets * ways) unused; sets }

  let clear memo = Array.fill memo.entries 0 (Array.length memo.entries) unused

  (* Digests are linear in their entries' hashes, whose low bits are a
     namespace's and a kind's ({!hash_key}), so the low bits of a pair of
     digests alone would place the certificates of one namespace in one set.
     A 64-bit finaliser (xor-shift, multiply, xor-shift) spreads every bit of
     both digests over the bits that choose the set. *)
  let first_way memo a b =
    let h = digest a * 0x100000001b3 + digest b in
    let h = (h lxor (h lsr 31)) * 0x3f58476d1ce4e5b9 in
    let h = (h lxor (h lsr 29)) * 0x14d049bb133111eb in
    ((h lxor (h lsr 32)) land (memo.sets - 1)) * ways

  (* The way of [first] onwards that records the pair, or [ways]. *)
  let rec find entries first a b way =
    if way = ways then way
    else
      let entry = entries.(first + way) in
      if entry.left == a && entry.right == b then way else find entries first a b (way + 1)

  (* [entry] made the first of its set, the entries before way [way] moving
     down one, so that the entry at [way], or the last where [way] is
     [ways], leaves its place. *)
  let promote entries first way entry =
    for w = min way (ways - 1) downto 1 do entries.(first + w) <- entries.(first + w - 1) done;
    entries.(first) <- entry

  (* A certificate that contains the other is already their union and cannot
     disagree with it; inclusion is decided without building or merging
     nodes, so that case costs no allocation. *)
  let compute a b =
    if subset b a then a else if subset a b then b else union a b

  let union memo a b =
    let entries = memo.entries in
    let first = first_way memo a b in
    match find entries first a b 0 with
    | 0 -> entries.(first).union
    | way when way < ways ->
        let entry = entries.(first + way) in
        promote entries first way entry;
        entry.union
    | way ->
        let union = compute a b in
        promote entries first way { left = a; right = b; union };
        union
end
