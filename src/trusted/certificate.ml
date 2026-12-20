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

let hash_key key =
  let tag, name = match key with Type_name n -> 0, n | Constant_name n -> 1, n | Axiom_name n -> 2, n in
  (Hashtbl.hash name lsl 2) lor tag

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
