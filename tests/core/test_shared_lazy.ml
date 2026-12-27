(** A value computed on first use may be forced by several domains at once. *)
open Graded
open Check

let () =
  run "domains forcing at once all receive the one value stored" (fun () ->
      let computed = Atomic.make 0 in
      let value = Shared_lazy.make (fun () -> Atomic.incr computed; Unix.sleepf 0.01; ref ()) in
      let start = Atomic.make false in
      let forcing = List.init 4 (fun _ -> Domain_budget.spawn (fun () ->
          while not (Atomic.get start) do Domain.cpu_relax () done;
          Shared_lazy.force value)) in
      Atomic.set start true;
      let results = List.map Domain.join forcing in
      check "every domain received the same value" (List.for_all (( == ) (Shared_lazy.force value)) results);
      check "the value was computed at least once and at most once a domain"
        (Atomic.get computed >= 1 && Atomic.get computed <= 4));
  run "a computation that fails stores nothing, and a later force computes again" (fun () ->
      let attempts = ref 0 in
      let value = Shared_lazy.make (fun () -> incr attempts; if !attempts = 1 then failwith "first" else !attempts) in
      (match Shared_lazy.force value with
       | _ -> check "the failure is raised" false
       | exception Failure message -> check_eq "the failure is raised" ~show:Fun.id "first" message);
      check_eq "the second force computes" ~show:string_of_int 2 (Shared_lazy.force value);
      check_eq "and the value is kept" ~show:string_of_int 2 (Shared_lazy.force value));
  finish ()
