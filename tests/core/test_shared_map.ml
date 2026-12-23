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
         | _ -> actual := Actual.add key value !actual; expected := Expected.add key value !expected);
        check_eq (Printf.sprintf "all entries and their canonical order after step %d" step) ~show:(fun entries ->
            String.concat "; " (List.map (fun (key, value) -> Printf.sprintf "%d=%d" key value) entries))
          (Expected.bindings !expected) (Actual.bindings !actual);
        check (Printf.sprintf "lookup of %d agrees with the model after step %d" key step) (Actual.find_opt key !actual = Expected.find_opt key !expected)
      done;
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
  run "a conflict that combine refuses is the union's to raise, and control exceptions propagate from the lookups" (fun () ->
      let module Actual = Shared_map.Make (Int) in
      let large = Actual.add 1 "one" (Actual.add 2 "two" Actual.empty) and small = Actual.add 2 "deux" Actual.empty in
      let conflicting _ left right = if String.equal left right then Some left else Refusal.refuse "the two values conflict" in
      check "the union raises the refusal as splitting would, and not as a Failure"
        (match Actual.union conflicting large small with
         | _ -> false
         | exception Refusal.Refused "the two values conflict" -> true);
      check "the same in the other order"
        (match Actual.union conflicting small large with
         | _ -> false
         | exception Refusal.Refused "the two values conflict" -> true);
      check "cancellation raised while deciding whether one map holds the other propagates"
        (match Actual.union (fun _ _ _ -> raise Control_exception.Cancelled) large small with
         | _ -> false
         | exception Control_exception.Cancelled -> true));
  finish ()
