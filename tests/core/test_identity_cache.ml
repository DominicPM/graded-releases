(** A full identity cache gives up the entry least recently used. *)
open Graded
open Check

let cache = Identity_cache.create ~capacity:2 ~same:( == )

let () =
  run "a value asked for again outlives one asked for once" (fun () ->
      let computed = ref [] in
      let value key = Identity_cache.find_or_compute cache key (fun () -> computed := key :: !computed; String.length key) in
      let shared = "shared" and first = "first" and second = "second" in
      ignore (value shared);
      ignore (value first);
      ignore (value shared);
      ignore (value second);
      ignore (value shared);
      check "the value used between the others was computed once"
        (List.length (List.filter (( == ) shared) !computed) = 1);
      ignore (value first);
      check "the one left unused was the one given up"
        (List.length (List.filter (( == ) first) !computed) = 2));
  finish ()
