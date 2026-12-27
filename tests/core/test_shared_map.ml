(** Persistent ordered maps whose unions and transformations share the
    structure of what they are built from. *)
open Graded
open Check

let () =
  run "shared maps agree with an independent ordered-map model" (fun () ->
      let module Actual = Shared_map.Make (Int) in
      let module Expected = Map.Make (Int) in
      let actual = ref Actual.empty and expected = ref Expected.empty in
      let random = random_state [|7919; 104729|] in
      for step = 1 to 1200 do
        let key = Random.State.int random 256 and value = Random.State.int random 1000 in
        (match step mod 5 with
         | 0 ->
             let keep key value = (key + value) mod 7 <> 0 in
             actual := Actual.filter keep !actual;
             expected := Expected.filter keep !expected
         | 1 ->
             let change key value = if (key + value) mod 11 = 0 then None else Some (value + 1) in
             actual := Actual.filter_map change !actual;
             expected := Expected.filter_map change !expected
         | 2 ->
             let entries = List.init 20 (fun _ -> Random.State.int random 256, Random.State.int random 1000) in
             let other = Actual.of_seq (List.to_seq entries) and model = Expected.of_seq (List.to_seq entries) in
             let combine key left right = if key mod 13 = 0 then None else Some (left - right) in
             actual := Actual.union combine !actual other;
             expected := Expected.union combine !expected model
         | 3 when step mod 3 = 0 ->
             actual := Actual.remove key !actual; expected := Expected.remove key !expected
         | 3 ->
             let change = function Some held when held mod 2 = 0 -> None | Some held -> Some (held + value) | None -> Some value in
             actual := Actual.update key change !actual; expected := Expected.update key change !expected
         | _ -> actual := Actual.add key value !actual; expected := Expected.add key value !expected);
        check_eq (Printf.sprintf "all entries and their canonical order after step %d" step) ~show:(fun entries ->
            String.concat "; " (List.map (fun (key, value) -> Printf.sprintf "%d=%d" key value) entries))
          (Expected.bindings !expected) (Actual.bindings !actual);
        check (Printf.sprintf "lookup of %d agrees with the model after step %d" key step) (Actual.find_opt key !actual = Expected.find_opt key !expected);
        check (Printf.sprintf "the least key from %d agrees with the model after step %d" key step)
          (Actual.find_first_opt (fun held -> held >= key) !actual = Expected.find_first_opt (fun held -> held >= key) !expected);
        let small value = value < 500 in
        check (Printf.sprintf "for_all agrees with the model after step %d" step)
          (Actual.for_all (fun _ value -> small value) !actual = Expected.for_all (fun _ value -> small value) !expected);
        check (Printf.sprintf "map agrees with the model after step %d" step)
          (Actual.bindings (Actual.map succ !actual) = Expected.bindings (Expected.map succ !expected))
      done;
      check "removing an absent key returns the map itself" (Actual.remove 1000 !actual == !actual);
      check "an update that changes nothing returns the map itself"
        (Actual.update 1000 (fun _ -> None) !actual == !actual);
      let unchanged = Actual.map_shared Fun.id in
      check "an unchanged transformation preserves the original tree" (unchanged !actual == !actual);
      (* A surviving map never keeps the values deleted from its predecessor. *)
      let released = Weak.create 1 in
      let make_survivor () =
        let payload = ref 7 in
        Weak.set released 0 (Some payload);
        Actual.filter (fun key _ -> key <> 0) (Actual.add 1 (ref 9) (Actual.add 0 payload Actual.empty)) in
      let survivor = make_survivor () in
      Gc.full_major ();
      check "deleted values have no retained history" (Weak.get released 0 = None);
      check "the retained binding remains" (!(Actual.find 1 survivor) = 9));
  run "maps built on several domains at once transform as one" (fun () ->
      (* A sharing transformation memoises nodes by serial: nodes built on
         different domains must never share one. *)
      let module Actual = Shared_map.Make (Int) in
      let domains = 4 and per_domain = 5000 in
      (* Each domain's keys form one range, so that the union keeps the
         subtrees each built. *)
      let built = List.init domains (fun index -> Domain.spawn (fun () ->
          List.fold_left (fun map key -> Actual.add (index * per_domain + key) key map) Actual.empty
            (List.init per_domain Fun.id))) |> List.map Domain.join in
      let joined = List.fold_left (Actual.union (fun _ left _ -> Some left)) Actual.empty built in
      let mapped = Actual.map_shared (fun value -> value + 1) joined in
      check "every binding of every domain's map is transformed once"
        (Actual.bindings mapped = List.init (domains * per_domain) (fun key -> key, key mod per_domain + 1)));
  run "a union with a map holding the other is that map, built without allocating" (fun () ->
      let module Actual = Shared_map.Make (Int) in
      let values = Array.init 4096 (fun key -> string_of_int key) in
      let build keys = List.fold_left (fun map key -> Actual.add key values.(key) map) Actual.empty keys in
      let large = build (List.init 4096 Fun.id) and small = build (List.init 1024 (fun key -> 3 * key)) in
      (* Each lookup and each call of [combine] allocates its option, two words. *)
      let calls = ref 0 in
      let keep_left _ left _ = incr calls; Some left and keep_right _ _ right = incr calls; Some right in
      let before = Gc.minor_words () in
      let contained = Actual.union keep_left large small and containing = Actual.union keep_right small large in
      let allocated = Gc.minor_words () -. before in
      check "the larger map, joined with what it holds, is itself" (contained == large);
      check "and joined into the smaller, keeping its values, is itself" (containing == large);
      check (Printf.sprintf "neither union builds a map (%.0f words allocated over %d combinations)" allocated !calls)
        (allocated <= float_of_int (4 * !calls + 64));
      let extended = Actual.union keep_left large (Actual.add 5000 "extra" small) in
      check "a union adding an entry still builds the joined map"
        (Actual.bindings extended = List.init 4096 (fun key -> key, values.(key)) @ [5000, "extra"]));
  run "a union of maps neither of which holds the other shares the larger, whichever argument it is" (fun () ->
      let module Actual = Shared_map.Make (Int) in
      let build keys = List.fold_left (fun map key -> Actual.add key (string_of_int key) map) Actual.empty keys in
      (* Neither holds the other: each has keys of its own. *)
      let large = build (List.init 4096 (fun key -> 2 * key)) and small = build [1; 2001; 4001; 8191] in
      let keep_left _ left _ = Some left in
      let measured left right =
        let before = Gc.minor_words () in
        let joined = Actual.union keep_left left right in
        joined, Gc.minor_words () -. before in
      let forward, forward_words = measured small large and backward, backward_words = measured large small in
      let expected = List.sort compare (Actual.bindings large @ Actual.bindings small) in
      check "both orders hold every entry of both sides"
        (Actual.bindings forward = expected && Actual.bindings backward = expected);
      (* A copy of the larger side, as Stdlib.Map.union builds, is 4096
         nodes of 7 words; the four entries of the smaller cost paths of
         some 13 nodes each, besides the splitting and the lookups that find
         that neither holds the other. *)
      check (Printf.sprintf "neither order copies the larger side (%.0f and %.0f words)" forward_words backward_words)
        (forward_words < 4000. && backward_words < 4000.));
  run "a conflict that combine refuses is the union's to raise, and control exceptions propagate from the lookups" (fun () ->
      let module Actual = Shared_map.Make (Int) in
      let large = Actual.add 1 "one" (Actual.add 2 "two" Actual.empty) and small = Actual.add 2 "deux" Actual.empty in
      let conflicting _ left right = if String.equal left right then Some left else Refusal.refuse "the two values conflict" in
      check "the union raises the refusal as splitting would, and not as a Failure"
        (match Actual.union conflicting large small with
         | _ -> false
         | exception Refusal.Refused {reason = "the two values conflict"; _} -> true);
      check "the same in the other order"
        (match Actual.union conflicting small large with
         | _ -> false
         | exception Refusal.Refused {reason = "the two values conflict"; _} -> true);
      check "cancellation raised while deciding whether one map holds the other propagates"
        (match Actual.union (fun _ _ _ -> raise Control_exception.Cancelled) large small with
         | _ -> false
         | exception Control_exception.Cancelled -> true));
  run "a difference, and the changes between two maps, agree with lookups, whatever the two maps share" (fun () ->
      let module Actual = Shared_map.Make (Int) in
      let random = random_state [|31337; 2718|] in
      let naive left right = Actual.bindings (Actual.filter (fun key _ -> not (Actual.mem key right)) left) in
      (* Ints are immediate, so physically different values are unequal ones. *)
      let changes left right =
        let keys = List.sort_uniq compare (List.map fst (Actual.bindings left @ Actual.bindings right)) in
        List.filter_map (fun key -> match Actual.find_opt key left, Actual.find_opt key right with
            | Some value, Some value' when value = value' -> None
            | None, None -> None
            | value, value' -> Some (key, value, value')) keys in
      let show entries = String.concat "; " (List.map (fun (key, value) -> Printf.sprintf "%d=%d" key value) entries) in
      let grow map count = List.fold_left (fun map _ ->
          Actual.add (Random.State.int random 4096) (Random.State.int random 1000) map) map (List.init count Fun.id) in
      for round = 1 to 200 do
        (* A common ancestor, from which each side departs by insertions,
           replacements and removals, so that the two share some subtrees
           physically and differ along the paths to what changed. *)
        let base = grow Actual.empty (Random.State.int random 600) in
        let depart map = match Random.State.int random 3 with
          | 0 -> grow map (Random.State.int random 40)
          | 1 -> Actual.filter (fun key _ -> (key + round) mod 17 <> 0) (grow map (Random.State.int random 10))
          | _ -> map in
        let left = depart base and right = depart base in
        List.iter (fun (what, left, right) ->
            check_eq (Printf.sprintf "%s in round %d" what round) ~show (naive left right)
              (Actual.bindings (Actual.difference left right));
            check (Printf.sprintf "the changes between %s, in round %d, are those of the model" what round)
              (List.rev (Actual.fold_changes (fun key value held found -> (key, value, held) :: found) left right [])
               = changes left right))
          ["the left beyond the right", left, right; "the right beyond the left", right, left;
           "the left beyond an unrelated map", left, grow Actual.empty 300;
           "the left beyond itself", left, left; "the left beyond nothing", left, Actual.empty;
           "nothing beyond the left", Actual.empty, left];
        check (Printf.sprintf "a map less itself is empty, round %d" round) (Actual.is_empty (Actual.difference left left));
        check (Printf.sprintf "a map less the empty map is itself, round %d" round) (Actual.difference left Actual.empty == left)
      done);
  run "a difference from a map it was built from visits only what was added" (fun () ->
      let module Actual = Shared_map.Make (Int) in
      let joined = List.fold_left (fun map key -> Actual.add (2 * key) key map) Actual.empty (List.init 100_000 Fun.id) in
      let declared = List.fold_left (fun map key -> Actual.add (2 * key + 1) key map) joined [17; 4_001; 99_999; 150_001] in
      let before = Gc.minor_words () in
      let own = Actual.difference declared joined in
      let allocated = Gc.minor_words () -. before in
      check "the difference is exactly the added entries"
        (Actual.bindings own = [35, 17; 8_003, 4_001; 199_999, 99_999; 300_003, 150_001]);
      (* A lookup for each of the 100,000 shared entries would allocate an
         option for each; passing over shared subtrees allocates only along
         the four changed paths. *)
      check (Printf.sprintf "shared subtrees are passed over whole (%.0f words allocated)" allocated)
        (allocated < 20_000.));
  run "inclusion agrees with lookups, and passes over what the two maps share" (fun () ->
      let module Actual = Shared_map.Make (Int) in
      let random = random_state [|1618; 3399|] in
      let naive large small = Actual.for_all (fun key value -> Actual.find_opt key large = Some value) small in
      let equal _ held value = held = value in
      let grow map count = List.fold_left (fun map _ ->
          Actual.add (Random.State.int random 4096) (Random.State.int random 1000) map) map (List.init count Fun.id) in
      for round = 1 to 200 do
        let base = grow Actual.empty (Random.State.int random 600) in
        let depart map = match Random.State.int random 3 with
          | 0 -> grow map (Random.State.int random 40)
          | 1 -> Actual.filter (fun key _ -> (key + round) mod 17 <> 0) map
          | _ -> map in
        let left = depart base and right = depart base in
        List.iter (fun (what, large, small) ->
            check (Printf.sprintf "%s, round %d" what round) (Actual.includes equal large small = naive large small))
          ["the left in the right", right, left; "the right in the left", left, right;
           "the base in the left", left, base; "the left in the base", base, left;
           "an unrelated map in the left", left, grow Actual.empty 50; "the empty map in the left", left, Actual.empty]
      done;
      let joined = List.fold_left (fun map key -> Actual.add (2 * key) key map) Actual.empty (List.init 100_000 Fun.id) in
      let extended = List.fold_left (fun map key -> Actual.add (2 * key + 1) key map) joined [17; 4_001; 99_999; 150_001] in
      let visited = ref 0 in
      let counted _ held value = incr visited; held = value in
      check "a map holds the map it was built from" (Actual.includes counted extended joined);
      (* A lookup for each of the 100,000 entries would compare each pair of
         values; passing over shared subtrees compares only along the four
         changed paths. *)
      check (Printf.sprintf "shared subtrees are passed over whole (%d values compared)" !visited) (!visited < 1_000);
      check "the map it was built from lacks what was added" (not (Actual.includes equal joined extended)));
  finish ()
