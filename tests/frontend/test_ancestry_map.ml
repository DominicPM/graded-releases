(** Ancestry closures as maps from interned names: a union holds every key
    of either map with the left map's value where both have one, consults
    its caller exactly for the keys whose two values differ, returns the
    left map itself where that already has every key of the right, and a
    lookup and a fold agree with the bindings, whatever order and sharing
    the maps were built with, on one domain or several. *)
open Graded
open Check

(* Values compared physically, as ancestors are. *)
type value = { label : int }

module Map = Ancestry_map.Make (struct type t = value end)

module Ints = Stdlib.Map.Make (Int)

let of_model model = Ints.fold (fun key value map -> Map.union (fun _ _ -> ()) map (Map.singleton key value)) model Map.empty

let bindings map = List.rev (Map.fold (fun key value found -> (key, value) :: found) map [])

let same_bindings map model =
  List.equal (fun (key, value) (key', value') -> key = key' && value == value') (bindings map) (Ints.bindings model)

let () =
  run "a union is the left-biased union of its maps" (fun () ->
      let random = random_state [|7121; 104729|] in
      (* Few values per key, so that maps often share a key's value. *)
      let values = Array.init 64 (fun key -> Array.init 3 (fun label -> {label = (key * 3) + label})) in
      let model () =
        let span = 1 + Random.State.int random 64 in
        List.fold_left (fun model _ ->
            let key = Random.State.int random span in
            Ints.add key values.(key).(Random.State.int random 3) model) Ints.empty
          (List.init (Random.State.int random 40) Fun.id) in
      for round = 1 to 400 do
        let left = model () and right = model () in
        let left_map = of_model left and right_map = of_model right in
        let met = ref [] in
        let union = Map.union (fun known other -> met := (known, other) :: !met) left_map right_map in
        let expected = Ints.union (fun _ known _ -> Some known) left right in
        check (Printf.sprintf "round %d holds every binding, the left's first" round) (same_bindings union expected);
        let differing = Ints.fold (fun key known found -> match Ints.find_opt key right with
            | Some other when other != known -> (known, other) :: found
            | Some _ | None -> found) left [] in
        check (Printf.sprintf "round %d consults its caller for exactly the keys whose values differ" round)
          (List.sort compare (List.map (fun (a, b) -> a.label, b.label) !met)
           = List.sort compare (List.map (fun (a, b) -> a.label, b.label) differing));
        if Ints.for_all (fun key _ -> Ints.mem key left) right then
          check (Printf.sprintf "round %d returns the left map where it has every key" round) (union == left_map);
        check (Printf.sprintf "round %d counts and finds its bindings" round)
          (Map.cardinal union = Ints.cardinal expected
           && List.for_all (fun key -> Option.equal ( == ) (Map.find_opt key union) (Ints.find_opt key expected)
                                       && Map.mem key union = Ints.mem key expected) (List.init 70 Fun.id))
      done);

  run "a caller may refuse a union" (fun () ->
      let left = Map.singleton 3 {label = 0} and right = Map.singleton 3 {label = 1} in
      check "the refusal propagates"
        (match Map.union (fun _ _ -> raise Exit) left right with _ -> false | exception Exit -> true));

  run "maps built on other domains combine by content" (fun () ->
      let shared = {label = 1} in
      let build keys = Domain.join (Domain.spawn (fun () ->
          List.fold_left (fun map key -> Map.union (fun _ _ -> ()) map (Map.singleton key shared)) Map.empty keys)) in
      let evens = build [0; 2; 4; 6; 8] and odds = build [1; 3; 5; 7; 9] and again = build [0; 2; 4; 6; 8] in
      let met = ref 0 in
      let union = Map.union (fun _ _ -> incr met) (Map.union (fun _ _ -> incr met) evens odds) again in
      check "the union holds each key once with its value"
        (List.equal (fun (key, value) (key', value') -> key = key' && value == value')
           (bindings union) (List.init 10 (fun key -> key, shared)));
      check "equal values built apart are not differences" (!met = 0));

  run "a name keeps its identifier" (fun () ->
      let name = "Test.Ancestry_map.Interned" in
      check "an unknown name has none" (Ancestry_map.interned (name ^ ".Never") = None);
      let key = Ancestry_map.intern name in
      check "interning again gives the same identifier"
        (Ancestry_map.intern name = key && Ancestry_map.interned name = Some key));
  finish ()
