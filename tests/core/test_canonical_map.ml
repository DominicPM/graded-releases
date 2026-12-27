(** Persistent maps whose shape is fixed by the keys they hold. *)
open Graded
open Check

module Actual = Canonical_map.Make (struct type t = int let index key = key end)
module Expected = Map.Make (Int)

let bindings map = List.rev (Actual.fold (fun key value found -> (key, value) :: found) map [])
let show entries = String.concat "; " (List.map (fun (key, value) -> Printf.sprintf "%d=%d" key value) entries)
let build entries = List.fold_left (fun map (key, value) -> Actual.add key value map) Actual.empty entries

let () =
  run "canonical maps agree with an independent ordered-map model" (fun () ->
      let random = random_state [|6151; 12289|] in
      let actual = ref Actual.empty and expected = ref Expected.empty in
      (* Keys over the whole range of nonnegative integers, the highest bit
         included, and some close together. *)
      let random_key () = match Random.State.int random 3 with
        | 0 -> Random.State.int random 256
        | 1 -> max_int - Random.State.int random 256
        | _ -> Random.State.bits random lsl 32 lor Random.State.bits random in
      for step = 1 to 1500 do
        let key = random_key () and value = Random.State.int random 1000 in
        (match step mod 3 with
         | 0 ->
             let entries = List.init (Random.State.int random 30) (fun _ -> random_key (), Random.State.int random 1000) in
             (* The calls are logged, to compare with the keys both hold. *)
             let calls = ref [] in
             let combine key left right = calls := key :: !calls; left - right in
             let model = Expected.of_seq (List.to_seq entries) in
             let both = Expected.bindings (Expected.filter (fun key _ -> Expected.mem key model) !expected) in
             actual := Actual.union combine !actual (build entries);
             expected := Expected.union (fun _ left right -> Some (left - right)) !expected model;
             check (Printf.sprintf "combine is called once for each key both hold, in increasing order, step %d" step)
               (List.rev !calls = List.map fst both)
         | _ -> actual := Actual.add key value !actual; expected := Expected.add key value !expected);
        check_eq (Printf.sprintf "all entries, in increasing order, after step %d" step) ~show
          (Expected.bindings !expected) (bindings !actual);
        check (Printf.sprintf "lookup of %d agrees with the model after step %d" key step)
          (Actual.find_opt key !actual = Expected.find_opt key !expected)
      done;
      invalid_with "a negative index is refused" "Canonical_map: a key has a negative index"
        (fun () -> Actual.add (-1) 0 Actual.empty));

  run "a map's shape is fixed by its keys, however it was built" (fun () ->
      let random = random_state [|8191; 524287|] in
      for round = 1 to 100 do
        let entries = List.init (Random.State.int random 200) (fun key -> key * 7 + Random.State.int random 7, key) in
        let shuffled = List.map snd (List.sort compare (List.map (fun entry -> Random.State.bits random, entry) entries)) in
        let halves = List.filteri (fun index _ -> index mod 2 = 0) shuffled, List.filteri (fun index _ -> index mod 2 = 1) shuffled in
        let joined = Actual.union (fun _ left _ -> left) (build (fst halves)) (build (snd halves)) in
        (* Keys and values are integers, so structural equality compares
           the two tries' shapes. *)
        check (Printf.sprintf "insertion order leaves the trie unchanged, round %d" round) (build entries = build shuffled);
        check (Printf.sprintf "a union is the trie of the joined keys, round %d" round) (joined = build entries)
      done);

  run "a union keeps what the other side adds nothing to" (fun () ->
      let values = Array.init 8192 (fun key -> key) in
      let large = build (List.init 4096 (fun key -> key, values.(key)))
      and small = build (List.init 1024 (fun key -> 3 * key, values.(3 * key))) in
      let keep_left _ left _ = left and keep_right _ _ right = right in
      let before = Gc.minor_words () in
      let contained = Actual.union keep_left large small and containing = Actual.union keep_right small large in
      let allocated = Gc.minor_words () -. before in
      check "the larger map, joined with what it holds, is itself" (contained == large);
      check "and joined into the smaller, keeping its values, is itself" (containing == large);
      check (Printf.sprintf "neither union allocates (%.0f words)" allocated) (allocated < 64.);
      check "a map joined with itself is itself" (Actual.union keep_left large large == large);
      check "the empty map joins as nothing" (Actual.union keep_left Actual.empty large == large
                                              && Actual.union keep_left large Actual.empty == large);
      check "adding a binding held already is the map itself" (Actual.add 7 values.(7) large == large));

  run "maps joined from shared parts cost only what tells them apart" (fun () ->
      (* As an importer's registry joins its imports': each part is a block
         of consecutive keys, and two maps built separately from the same
         parts, in different orders, share every part physically. *)
      let parts = List.init 256 (fun part -> build (List.init 16 (fun key -> part * 16 + key, key))) in
      let combine_calls = ref 0 in
      let join = List.fold_left (Actual.union (fun _ left _ -> incr combine_calls; left)) Actual.empty in
      let forward = join parts and backward = join (List.rev parts) in
      let extra = Actual.add 100_000 0 backward in
      combine_calls := 0;
      let before = Gc.minor_words () in
      let joined = Actual.union (fun _ left _ -> incr combine_calls; left) forward extra in
      let allocated = Gc.minor_words () -. before in
      check "the union holds every key" (bindings joined = bindings extra);
      check (Printf.sprintf "combine meets no key of a shared part (%d calls)" !combine_calls) (!combine_calls = 0);
      (* 256 parts of 16 keys: copying them would cost thousands of words,
         and walking each key would visit 4096 leaves. *)
      check (Printf.sprintf "the union builds only the paths above the parts (%.0f words)" allocated) (allocated < 3000.);
      check "inclusion holds" (Actual.includes (fun _ held value -> held = value) joined forward));

  run "inclusion agrees with lookups, and passes over what the two maps share" (fun () ->
      let random = random_state [|2311; 4409|] in
      let naive large small =
        List.for_all (fun (key, value) -> Actual.find_opt key large = Some value) (bindings small) in
      let equal _ held value = held = value in
      let grow map count = List.fold_left (fun map _ ->
          Actual.add (Random.State.int random 4096) (Random.State.int random 1000) map) map (List.init count Fun.id) in
      for round = 1 to 200 do
        let base = grow Actual.empty (Random.State.int random 600) in
        let depart map = if Random.State.bool random then grow map (Random.State.int random 40) else map in
        let left = depart base and right = depart base in
        List.iter (fun (what, large, small) ->
            check (Printf.sprintf "%s, round %d" what round) (Actual.includes equal large small = naive large small))
          ["the left in the right", right, left; "the right in the left", left, right;
           "the base in the left", left, base; "the left in the base", base, left;
           "an unrelated map in the left", left, grow Actual.empty 50; "the empty map in the left", left, Actual.empty;
           "the left in the empty map", Actual.empty, left]
      done;
      let calls = ref 0 in
      let base = grow Actual.empty 2000 in
      let extended = Actual.add 5000 1 base in
      check "a map includes one it was built from" (Actual.includes (fun _ _ _ -> incr calls; true) extended base);
      check (Printf.sprintf "without testing the values they share (%d tests)" !calls) (!calls = 0));
  finish ()
