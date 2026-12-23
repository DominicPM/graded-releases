(** A pool of page writers stops its producer as soon as one of its tasks
    fails, and under memory pressure works on one thing at a time. *)
open Graded_presentation
open Check

let () =
  run "a failed task is raised by the next submission" (fun () ->
      let pool = Parallel.pool ~workers:1 ~capacity:1 () in
      Fun.protect ~finally:(fun () -> Parallel.abandon pool) (fun () ->
          Parallel.submit pool (fun () -> failwith "first");
          (* The worker records the failure once the task has run; until it
             has, a submission waits or is queued and dropped unrun. *)
          let rec raised count =
            count > 0
            && match Parallel.submit pool ignore with
            | () -> raised (count - 1)
            | exception Failure message -> message = "first" || raised (count - 1) in
          check "the failure reaches the producer" (raised 1_000_000);
          check "and is raised again rather than queueing more"
            (match Parallel.submit pool ignore with () -> false | exception Failure message -> message = "first")));
  run "a map whose domain cannot be spawned starts no further item" (fun () ->
      let started = Atomic.make 0 and spawns = ref 0 in
      let hook = function
        | Graded.Domain_budget.For_test.Before_commit -> incr spawns; if !spawns = 2 then failwith "no domain"
        | Before_heap | Before_seed -> () in
      let outcome = Graded.Domain_budget.For_test.with_startup hook (fun () ->
          match Parallel.map ~jobs:3 (List.to_seq (List.init 400 Fun.id))
                  (fun index -> Atomic.incr started; Unix.sleepf 0.002; index) with
          | _ -> "finished"
          | exception Failure message -> message) in
      check_eq "the failure to spawn is raised" ~show:Fun.id "no domain" outcome;
      check "the domain already spawned stopped taking items" (Atomic.get started < 200));
  run "a pool that fails nothing finishes every task" (fun () ->
      let pool = Parallel.pool ~workers:2 ~capacity:2 () in
      let count = Atomic.make 0 in
      for _ = 1 to 100 do Parallel.submit pool (fun () -> Atomic.incr count) done;
      Parallel.finish pool;
      check_eq "every task ran" ~show:string_of_int 100 (Atomic.get count));
  (* Physical memory of one byte: any live data is near exhausting it. *)
  let under_pressure action =
    Fun.protect ~finally:(fun () -> Graded.Runtime_memory.install_host ~physical_bytes:0 ~footprint:(fun () -> 0) ~available:(fun () -> 0))
      (fun () ->
         Graded.Runtime_memory.install_host ~physical_bytes:1 ~footprint:(fun () -> 0) ~available:(fun () -> 0);
         check "the fixture is pressured" (Graded.Runtime_memory.pressured ());
         action ()) in
  (* The most items ever under way at once while [action] runs [task]s. *)
  let widest action =
    let running = Atomic.make 0 and widest = Atomic.make 0 in
    let task () =
      let now = 1 + Atomic.fetch_and_add running 1 in
      let rec raise_to () = let seen = Atomic.get widest in
        if now > seen && not (Atomic.compare_and_set widest seen now) then raise_to () in
      raise_to ();
      Unix.sleepf 0.002;
      Atomic.decr running in
    action task;
    Atomic.get widest in
  run "under memory pressure a map works on one item at a time, and finishes" (fun () ->
      under_pressure (fun () ->
          let results = ref [] in
          let width = widest (fun task -> results := Parallel.map ~jobs:4 (List.to_seq (List.init 40 Fun.id))
                                             (fun index -> task (); index)) in
          check_eq "one at a time" ~show:string_of_int 1 width;
          check "every item, in order" (!results = List.init 40 Fun.id)));
  run "under memory pressure a pool runs one task at a time, and finishes" (fun () ->
      under_pressure (fun () ->
          let count = Atomic.make 0 in
          let width = widest (fun task ->
              let pool = Parallel.pool ~workers:4 ~capacity:4 () in
              for _ = 1 to 40 do Parallel.submit pool (fun () -> task (); Atomic.incr count) done;
              Parallel.finish pool) in
          check_eq "one at a time" ~show:string_of_int 1 width;
          check_eq "every task ran" ~show:string_of_int 40 (Atomic.get count)));
  run "a map within a budget works on a heavy item alone, and finishes" (fun () ->
      (* Weights by position: two heavy items among light ones. *)
      let weights = Array.init 40 (fun index -> if index = 10 || index = 11 then 100 else 1) in
      let lock = Mutex.create () and running = ref [] and alone = ref true in
      let results = Parallel.map ~jobs:4 ~budget:(100, fun index -> weights.(index)) (List.to_seq (List.init 40 Fun.id))
          (fun index ->
             Mutex.protect lock (fun () ->
                 running := index :: !running;
                 if List.exists (fun other -> weights.(other) = 100) !running && List.length !running > 1 then
                   alone := false);
             Unix.sleepf 0.002;
             Mutex.protect lock (fun () -> running := List.filter (( <> ) index) !running);
             index) in
      check "every item, in order" (results = List.init 40 Fun.id);
      check "a heavy item is never worked on beside another" !alone);
  run "a pool within a budget runs a heavy task alone, and finishes" (fun () ->
      let lock = Mutex.create () and running = ref [] and alone = ref true and count = Atomic.make 0 in
      let pool = Parallel.pool ~workers:4 ~capacity:4 ~budget:100 () in
      for index = 0 to 39 do
        let heavy = index = 10 || index = 11 in
        Parallel.submit pool ~weight:(if heavy then 100 else 1) (fun () ->
            Mutex.protect lock (fun () ->
                running := heavy :: !running;
                if List.mem true !running && List.length !running > 1 then alone := false);
            Unix.sleepf 0.002;
            Mutex.protect lock (fun () -> running := List.tl !running);
            Atomic.incr count)
      done;
      Parallel.finish pool;
      check "a heavy task never runs beside another" !alone;
      check_eq "every task ran" ~show:string_of_int 40 (Atomic.get count));
  finish ()
