(** Observable concurrency, ownership, accounting and cleanup contracts. *)
open Graded
open Check

let await control predicate =
  let deadline = patient_deadline () in
  while not (predicate ()) do
    Search_control.poll control;
    if Deadline.expired deadline then failwith "scheduler barrier timed out";
    Unix.sleepf 0.001
  done

let () =
  (* Every test below runs: its rule sets GRADED_CORES to 2, so that the
     scheduler has two workers to overlap and room for more beyond them,
     whatever the machine.  Fewer is a failure, never a silent skip. *)
  let limit = (Theory_scheduler.usage ()).limit in
  let enough = limit >= 2 && limit < Domain_budget.theory_workers in
  run "the scheduler has the workers these tests overlap" (fun () ->
      check (Printf.sprintf "at least two workers and fewer than %d, not %d; run with GRADED_CORES=2 on two or more cores"
               Domain_budget.theory_workers limit) enough);
  (* The tests below would wait for a second worker that never comes. *)
  if not enough then exit 0;
  run "worker startup faults are synchronous and never strand other loads" (fun () ->
      check "startup aborts settle ownership and preserve independent loads" (succeeds_in_child ["graded: a theory task callback failed: "] (fun () ->
             let ensure message condition = if not condition then failwith message in
             let await message predicate =
               let deadline = patient_deadline () in
               while not (predicate ()) do
                 if Deadline.expired deadline then failwith message;
                 Unix.sleepf 0.001
               done in
             let run source ran = Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None)
                 ~independent:false ~jobs:2 ~control:(Search_control.start Search_control.default)
                 ~dependencies:(Array.make 2 []) ~prepare:(fun index _ ->
                   ignore (Sys.opaque_identity source); Atomic.incr ran; index)
                 ~successful:(fun _ -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ()) in
             List.iter (fun wanted -> List.iter (fun error ->
                 let weak = Weak.create 1 and ran = Atomic.make 0 and fired = Atomic.make false in
                 let scope () =
                   let source = Source.make ~uri:"memory:///failed-startup" ~version:1 (String.make 65536 's') in
                   Weak.set weak 0 (Some source);
                   let hook phase =
                     ignore (Sys.opaque_identity source);
                     if phase = wanted then (Atomic.set fired true; raise error) in
                   let exact = try Domain_budget.For_test.with_startup hook (fun () -> run source ran); false
                     with caught -> caught == error in
                   ensure "startup lost its original exception" exact in
                 scope ();
                 ensure "startup checkpoint was not reached" (Atomic.get fired);
                 ensure "an aborted worker entered caller work" (Atomic.get ran = 0);
                 let use = Theory_scheduler.usage () in
                 ensure "startup leaked reserved workers or queued tasks"
                   (use.workers = 0 && use.running = 0 && use.queued = 0);
                 (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
                 ensure "failed startup retained its callback/source" (not (Weak.check weak 0)))
                 [Out_of_memory; Stack_overflow; Search_control.Cancelled; Sys.Break; Failure "startup fault"])
               [Domain_budget.For_test.Before_heap; Before_seed; Before_commit];
             let entered_a = Atomic.make false and entered_b = Atomic.make false
             and release_a = Atomic.make false and release_b = Atomic.make false in
             let ran = Atomic.make 0 in
             let load entered release error () =
               let source = Source.make ~uri:"memory:///shared-startup" ~version:1 "shared startup" in
               let hook = function
                 | Domain_budget.For_test.Before_seed ->
                     Atomic.set entered true;
                     await "startup gate was not released" (fun () -> Atomic.get release);
                     raise error
                 | _ -> () in
               try Domain_budget.For_test.with_startup hook (fun () -> run source ran); None
               with error -> Some error in
             let first = Domain.spawn (load entered_a release_a Sys.Break) in
             await "first startup did not enter" (fun () -> Atomic.get entered_a);
             let second = Domain.spawn (load entered_b release_b Out_of_memory) in
             (try
                await "another load did not queue behind startup" (fun () -> (Theory_scheduler.usage ()).queued >= 2);
                await "second startup did not enter" (fun () -> Atomic.get entered_b);
                Atomic.set release_b true;
                await "failed second startup kept a reservation" (fun () -> (Theory_scheduler.usage ()).workers = 1);
                Atomic.set release_a true;
                ensure "the interrupted creator lost its interrupt" (Domain.join first = Some Sys.Break);
                ensure "another load inherited the creator's interrupt or stayed stranded"
                  (match Domain.join second with Some (Search_control.Resource_limit _) -> true | _ -> false)
              with error -> Atomic.set release_a true; Atomic.set release_b true;
                (try ignore (Domain.join first) with _ -> ()); (try ignore (Domain.join second) with _ -> ()); raise error);
             ensure "stranded startup work executed" (Atomic.get ran = 0);
             let check_drain phase callback_error =
               let entered = Array.init 3 (fun _ -> Atomic.make false)
               and release = Array.init 3 (fun _ -> Atomic.make false) in
               let queued = Array.init 3 (fun _ -> Atomic.make false) in
               let armed = Atomic.make true and fired = Atomic.make false in
               let stopped = Atomic.make false and weak = Weak.create 3 in
               let load index () =
                 let source = Source.make ~uri:("memory:///drained" ^ string_of_int index) ~version:1 (String.make 65536 'd') in
                 Weak.set weak index (Some source);
                 let startup = function
                   | Domain_budget.For_test.Before_seed ->
                       Atomic.set entered.(index) true;
                       await "drain startup gate was not released" (fun () -> Atomic.get release.(index));
                       if index = 0 then raise Sys.Break else raise Out_of_memory
                   | _ -> () in
                 let handoff current =
                   if current = Theory_scheduler.For_test.Before_enqueue then Atomic.set queued.(index) true;
                   if index = 1 && current = phase && Atomic.compare_and_set armed true false then (
                     Atomic.set fired true; raise callback_error) in
                 try
                   Theory_scheduler.For_test.with_handoff handoff (fun () ->
                       Domain_budget.For_test.with_startup startup (fun () ->
                           Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:2
                             ~control:(Search_control.start {Search_control.default with cancelled = (fun () -> Atomic.get stopped)})
                             ~dependencies:(Array.make 2 []) ~prepare:(fun _ _ -> ignore (Sys.opaque_identity source); failwith "stranded body ran")
                             ~successful:(fun _ -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ())));
                   None
                 with error -> Some error in
               let first = Domain.spawn (load 0) in
               await "drain first startup did not enter" (fun () -> Atomic.get entered.(0));
               let second = Domain.spawn (load 1) and third = Domain.spawn (load 2) in
               let join domain = try ignore (Domain.join domain) with _ -> () in
               (try
                  await "later detached work was not queued" (fun () -> Atomic.get queued.(1) && Atomic.get queued.(2));
                  await "failed drain helpers kept reservations" (fun () ->
                      for index = 1 to 2 do
                        if Atomic.get entered.(index) then Atomic.set release.(index) true
                      done;
                      (Theory_scheduler.usage ()).workers = 1);
                  Atomic.set release.(0) true;
                  ensure "callback failure replaced the initiating interrupt" (Domain.join first = Some Sys.Break);
                  let failed = Domain.join second in
                  ensure "drained callback did not fire" (Atomic.get fired);
                  ensure "failing detached work had no terminal result"
                    (match failed with Some (Search_control.Resource_limit _) -> true
                     | Some error -> error == callback_error | None -> false);
                  ensure "a later detached task never received its resource refusal"
                    (match Domain.join third with Some (Search_control.Resource_limit _) -> true | _ -> false)
                with error -> Atomic.set stopped true; Array.iter (fun flag -> Atomic.set flag true) release;
                  List.iter join [first; second; third]; raise error);
               (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
               let use = Theory_scheduler.usage () in
               ensure "drain callback failure retained work, source or capacity"
                 (use.workers = 0 && use.running = 0 && use.queued = 0
                  && not (Weak.check weak 0) && not (Weak.check weak 1) && not (Weak.check weak 2)) in
             List.iter (fun phase -> List.iter (check_drain phase) [Out_of_memory; Failure "drain callback fault"])
               [Theory_scheduler.For_test.After_lease; Before_complete; Before_finish];
             let weak = Weak.create 1 in
             let succeed () =
               let source = Source.make ~uri:"memory:///successful-startup" ~version:1 (String.make 65536 'l') in
               Weak.set weak 0 (Some source);
               Domain_budget.For_test.with_startup (fun _ -> ignore (Sys.opaque_identity source))
                 (fun () -> run source ran) in
             succeed ();
             (try raise Exit with Exit -> ());
             await "a permanent worker retained its starter or startup hook" (fun () ->
                 Gc.full_major (); not (Weak.check weak 0));
             let use = Theory_scheduler.usage () in
             ensure "startup failures reduced usable worker capacity"
               (Atomic.get ran = 2 && use.workers > 0 && use.running = 0 && use.queued = 0);
             let body_error = Failure "body fault" in
             let domain = Domain_budget.spawn (fun () -> raise body_error) in
             ensure "work failure was confused with startup failure"
               (try ignore (Domain.join domain); false with caught -> caught == body_error))));

  run "pool handoff faults preserve task leases, nursery and worker capacity" (fun () ->
      (* Bound a stranded-task regression before the parent starts domains. *)
      check "injected handoffs drain and all permanent capacity remains usable" (succeeds_in_child ["graded: a theory task callback failed: "] (fun () ->
             let ensure message value = if not value then failwith message in
             let await message predicate =
               let deadline = patient_deadline () in
               while not (predicate ()) do
                 if Deadline.expired deadline then failwith message;
                 Unix.sleepf 0.001
               done in
             let words = 1024 * 1024 in
             Domain_budget.set_minor_heap words;
             let descriptor_count () =
               let path = if Sys.file_exists "/proc/self/fd" then "/proc/self/fd" else "/dev/fd" in
               Array.length (Sys.readdir path) in
             Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false
               ~jobs:2 ~control:(Search_control.start Search_control.default) ~dependencies:(Array.make 4 [])
               ~prepare:(fun index _ -> Unix.sleepf 0.001; index) ~successful:(fun _ -> true)
               ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ());
             let descriptors = descriptor_count () in
             let inject phase error =
               (* Only a worker that waited at the idle boundary restores. *)
               if phase = Theory_scheduler.For_test.Before_restore then
                 await "idle workers never rested" (fun () ->
                     Theory_scheduler.For_test.resting () = (Theory_scheduler.usage ()).workers);
               let weak = Weak.create 1 and armed = Atomic.make true and fired = Atomic.make false in
               let executed = Array.init 4 (fun _ -> Atomic.make 0) in
               let scoped () =
                 let source = Source.make ~uri:"memory:///pool-owned" ~version:1 (String.make 65536 'x') in
                 Weak.set weak 0 (Some source);
                 let hook current = if current = phase && Atomic.compare_and_set armed true false then (
                     Atomic.set fired true; raise error) in
                 let result = try
                     Theory_scheduler.For_test.with_handoff hook (fun () ->
                         Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false
                           ~jobs:2 ~control:(Search_control.start Search_control.default) ~dependencies:(Array.make 4 [])
                           ~prepare:(fun index _ ->
                             ignore (Sys.opaque_identity source);
                             ensure "restoration lost the configured nursery" ((Gc.get ()).minor_heap_size = words);
                             Atomic.incr executed.(index);
                             index)
                           ~successful:(fun _ -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ()));
                     None
                   with caught -> Some caught in
                 ensure "the intended handoff was not reached" (Atomic.get fired);
                 let refused = phase = Theory_scheduler.For_test.Before_enqueue
                               || phase = Theory_scheduler.For_test.Before_run in
                 ensure "the owned fault changed identity or disappeared"
                   (if refused then match result with Some caught -> caught == error | None -> false
                    else result = None);
                 Array.iter (fun count -> ensure "a task body was repeated" (Atomic.get count <= 1)) executed;
                 if not refused then Array.iter (fun count -> ensure "an unowned fault lost queued work" (Atomic.get count = 1)) executed in
               scoped ();
               (try raise Exit with Exit -> ());
               await "a completed fault retained a source or left pool ownership" (fun () ->
                   Gc.full_major ();
                   let use = Theory_scheduler.usage () in
                   use.running = 0 && use.queued = 0 && not (Weak.check weak 0));
               ensure "a failed load leaked its notification descriptors" (descriptor_count () = descriptors) in
             List.iter (fun phase -> List.iter (inject phase)
                 [Out_of_memory; Stack_overflow; Search_control.Cancelled; Failure "setup fault"])
               [Theory_scheduler.For_test.Before_enqueue; Before_restore; Before_take; Before_run];
             List.iter (inject Theory_scheduler.For_test.Before_complete) [Out_of_memory; Stack_overflow];
             (* Cancellation must join a task already dequeued but still in
                setup; its eventual failure callback still owns the wake pipe. *)
             let entered = Atomic.make false and released = Atomic.make false and cancel = Atomic.make false
             and observed = Atomic.make false and ended = Atomic.make false and selected = Atomic.make true in
             let weak = Weak.create 1 in
             let race () =
               let source = Source.make ~uri:"memory:///cancelled-setup" ~version:1 (String.make 65536 'c') in
               Weak.set weak 0 (Some source);
               let hook = function
                 | Theory_scheduler.For_test.Before_run when Atomic.compare_and_set selected true false ->
                     Atomic.set entered true;
                     await "setup gate was never released" (fun () -> Atomic.get released);
                     raise Out_of_memory
                 | _ -> () in
               let control = Search_control.start {Search_control.default with cancelled = (fun () ->
                   if Atomic.get cancel then (Atomic.set observed true; true) else false)} in
               let cancelled = try
                   Theory_scheduler.For_test.with_handoff hook (fun () ->
                       Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false
                         ~jobs:2 ~control ~dependencies:(Array.make 4 [])
                         ~prepare:(fun index _ -> ignore (Sys.opaque_identity source); index)
                         ~successful:(fun _ -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ()));
                   false
                 with Search_control.Cancelled -> true in
               Atomic.set ended true; cancelled in
             let coordinator = Domain.spawn race in
             (try
                await "the dequeued setup hook did not run" (fun () -> Atomic.get entered);
                Atomic.set cancel true;
                await "the coordinator did not observe cancellation" (fun () -> Atomic.get observed);
                ensure "load close returned before its dequeued setup lease settled" (not (Atomic.get ended));
                Atomic.set released true;
                ensure "cancellation lost its identity during setup failure" (Domain.join coordinator)
              with error -> Atomic.set released true;
                (try ignore (Domain.join coordinator) with _ -> ()); raise error);
             await "cancelled setup retained its source or notification pipe" (fun () ->
                 Gc.full_major ();
                 let use = Theory_scheduler.usage () in
                 not (Weak.check weak 0) && use.running = 0 && use.queued = 0
                 && descriptor_count () = descriptors);
             let active = Atomic.make 0 and opened = Atomic.make false and stopped = Atomic.make false in
             let limit = (Theory_scheduler.usage ()).limit in
             let load () =
               let control = Search_control.start {Search_control.default with cancelled = (fun () -> Atomic.get stopped)} in
               Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false
                 ~jobs:(limit + 1) ~control ~dependencies:(Array.make (limit + 1) [])
                 ~prepare:(fun index control ->
                   Atomic.incr active;
                   (try
                      await "pool could not resume all available cores" (fun () ->
                          Search_control.poll control; Atomic.get opened);
                      Atomic.decr active; index
                    with error -> Atomic.decr active; raise error))
                 ~successful:(fun _ -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ()) in
             let loads = List.init 2 (fun _ -> Domain.spawn load) in
             (try
                await "handoff failures reduced permanent pool capacity" (fun () -> Atomic.get active >= limit);
                Unix.sleepf 0.01;
                ensure "handoff failures over-credited running capacity" (Atomic.get active = limit);
                Atomic.set opened true;
                List.iter Domain.join loads
              with error -> Atomic.set stopped true; Atomic.set opened true;
                List.iter (fun domain -> try Domain.join domain with _ -> ()) loads; raise error);
             let use = Theory_scheduler.usage () in
             ensure "drained work left a running lease" (use.running = 0 && use.queued = 0 && Atomic.get active = 0);
             List.iter (fun error ->
                 let before = (Gc.get ()).minor_heap_size in
                 let exact = try Domain_budget.idle (fun () -> if Sys.opaque_identity true then raise error); false with caught -> caught == error in
                 ensure "idle changed a failure's identity or kept the small nursery"
                   (exact && (Gc.get ()).minor_heap_size = before))
               [Out_of_memory; Stack_overflow; Search_control.Cancelled])));

  run "a worker takes queued work without an idle boundary" (fun () ->
      (* A fresh process: every worker the pool spawns is one holding a core. *)
      check "queued work is taken directly and only waiting workers idle" (succeeds_in_child [] (fun () ->
             let ensure message value = if not value then failwith message in
             let await message predicate =
               let deadline = patient_deadline () in
               while not (predicate ()) do
                 if Deadline.expired deadline then failwith message;
                 Unix.sleepf 0.001
               done in
             let load ?(hook = ignore) ~jobs prepare =
               Theory_scheduler.For_test.with_handoff hook (fun () ->
                   Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs
                     ~control:(Search_control.start Search_control.default) ~dependencies:(Array.make jobs [])
                     ~prepare ~successful:(fun () -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ())) in
             let limit = (Theory_scheduler.usage ()).limit in
             let entered = Atomic.make 0 and freed = Atomic.make 0 in
             let holder = Domain.spawn (fun () -> load ~jobs:limit (fun index _ ->
                 Atomic.incr entered;
                 await "the held cores were never freed" (fun () -> Atomic.get freed > index))) in
             let restores = Atomic.make 0 and takes = Atomic.make 0 and ran = Atomic.make 0 in
             let counting = function
               | Theory_scheduler.For_test.Before_restore -> Atomic.incr restores
               | Before_take -> Atomic.incr takes
               | _ -> () in
             let queued = ref None in
             (try
                await "the holder did not occupy every core" (fun () -> Atomic.get entered = limit);
                ensure "the pool spawned a worker beyond those holding cores"
                  ((Theory_scheduler.usage ()).workers = limit);
                queued := Some (Domain.spawn (fun () -> load ~hook:counting ~jobs:2 (fun _ _ -> Atomic.incr ran)));
                await "the work was not queued behind the held cores" (fun () -> (Theory_scheduler.usage ()).queued = 2);
                Atomic.set freed 1;
                Option.iter Domain.join !queued;
                ensure "the queued work did not run" (Atomic.get ran = 2 && Atomic.get takes >= 2);
                ensure "a worker finding queued work waited at the idle boundary" (Atomic.get restores = 0);
                Atomic.set freed limit;
                Domain.join holder
              with error -> Atomic.set freed limit;
                (try Domain.join holder with _ -> ());
                (try Option.iter Domain.join !queued with _ -> ()); raise error);
             (* With nothing queued, every worker comes to rest at the boundary,
                and work arriving later wakes one there. *)
             await "idle workers never rested" (fun () ->
                 Theory_scheduler.For_test.resting () = (Theory_scheduler.usage ()).workers);
             Atomic.set restores 0;
             load ~hook:counting ~jobs:2 (fun _ _ -> ());
             ensure "a resting worker took work without restoring its nursery" (Atomic.get restores >= 1))));

  (* First, so that the pool's workers are spawned after the choice: the
     runtime would start them at its default minor heap. *)
  run "workers check with the minor heap the process chose" (fun () ->
      let words = 1024 * 1024 in
      Domain_budget.set_minor_heap words;
      let control = Search_control.start Search_control.default in
      let sizes = ref [] in
      Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:2 ~control
        ~dependencies:(Array.make 4 []) ~prepare:(fun _ _ -> (Gc.get ()).minor_heap_size)
        ~successful:(fun _ -> true) ~complete:(fun _ size -> sizes := size :: !sizes) ~publish:(fun _ _ -> ());
      check "every task ran with the chosen minor heap" (List.length !sizes = 4 && List.for_all (( = ) words) !sizes));
  run "siblings overlap and callbacks stay on the caller" (fun () ->
      let owner = Domain.self () in
      let entered = Atomic.make 0 and finished = Atomic.make 0 in
      let wrong_owner = ref false and order = ref [] in
      let caller () = if Domain.self () <> owner then wrong_owner := true in
      let control = Search_control.start {Search_control.default with
          cancelled = (fun () -> caller (); false);
          trace = Some (fun _ -> caller ())} in
      let prepare index =
        caller ();
        fun control ->
          if Domain.self () = owner then failwith "parallel work ran on caller";
          if index < 2 then (
            ignore (Atomic.fetch_and_add entered 1);
            await control (fun () -> Atomic.get entered = 2);
            ignore (Atomic.fetch_and_add finished 1))
          else if Atomic.get finished <> 2 then failwith "dependant started early";
          Search_control.report control ~engine:"test" "worker event";
          index in
      Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:2 ~control ~dependencies:[|[]; []; [0; 1]|]
        ~prepare ~successful:(fun _ -> true) ~complete:(fun _ _ -> caller ())
        ~publish:(fun index _ -> caller (); order := index :: !order);
      check "all callbacks belong to coordinator" (not !wrong_owner);
      check "a dependant is published after its dependencies"
        (match !order with 2 :: rest -> List.sort compare rest = [0; 1] | _ -> false));
  run "worker limit and domain reuse" (fun () ->
      let owner = Domain.self () and active = Atomic.make 0 and peak = Atomic.make 0 in
      let domains = ref [] in
      let control = Search_control.start Search_control.default in
      let prepare _ control =
        let n = Atomic.fetch_and_add active 1 + 1 in
        let rec record () = let old = Atomic.get peak in
          if old < n && not (Atomic.compare_and_set peak old n) then record () in
        record ();
        Search_control.poll control;
        Unix.sleepf 0.002;
        ignore (Atomic.fetch_and_add active (-1));
        Domain.self () in
      Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:2 ~control ~dependencies:(Array.make 12 [])
        ~prepare ~successful:(fun _ -> true) ~complete:(fun _ domain -> domains := domain :: !domains)
        ~publish:(fun _ _ -> ());
      check "at most two active tasks" (Atomic.get peak <= 2);
      (* The pool is shared by the process and grows only while every worker
         is busy, so twelve tasks two at a time reuse its workers; how many it
         holds depends on what ran before. *)
      check "tasks run on reused worker domains, never the caller's"
        (List.length (List.sort_uniq compare !domains) < 12 && not (List.mem owner !domains)));
  run "overlapping loads run at most the pool's limit of tasks at once" (fun () ->
      let loads = 5 and per_load = 8 in
      let active = Atomic.make 0 and peak = Atomic.make 0 and finished = Atomic.make 0 in
      let opened = Atomic.make false in
      let prepare _ control =
        let n = Atomic.fetch_and_add active 1 + 1 in
        let rec record () = let old = Atomic.get peak in
          if old < n && not (Atomic.compare_and_set peak old n) then record () in
        record ();
        await control (fun () -> Atomic.get opened);
        ignore (Atomic.fetch_and_add active (-1));
        ignore (Atomic.fetch_and_add finished 1) in
      let load () =
        let control = Search_control.start Search_control.default in
        Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:per_load ~control ~dependencies:(Array.make per_load [])
          ~prepare ~successful:(fun () -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ()) in
      let coordinators = List.init loads (fun _ -> Domain.spawn load) in
      let control = Search_control.start Search_control.default in
      let limit = (Theory_scheduler.usage ()).limit in
      check "the limit is the cores, within the domain budget"
        (limit = min Domain_budget.cores Domain_budget.theory_workers && limit < loads * per_load);
      (* No task finishes until opened, so the rest wait in the queue. *)
      await control (fun () -> Atomic.get active = limit && (Theory_scheduler.usage ()).queued = loads * per_load - limit);
      Atomic.set opened true;
      List.iter Domain.join coordinators;
      check (Printf.sprintf "at most %d tasks of the loads run at once" limit) (Atomic.get peak <= limit);
      check "the tasks beyond the limit wait and then run" (Atomic.get finished = loads * per_load));
  run "a task in a blocking wait leaves its core to another" (fun () ->
      (* One task more than the limit: the first waits, blocking, for all of
         them to have begun, which they can only if its core is given to the
         last. *)
      let limit = (Theory_scheduler.usage ()).limit in
      let tasks = limit + 1 in
      let entered = Atomic.make 0 in
      let all_entered control () = await control (fun () -> Atomic.get entered = tasks) in
      let prepare index control =
        ignore (Atomic.fetch_and_add entered 1);
        if index = 0 then Theory_scheduler.blocking (all_entered control) else all_entered control () in
      Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:tasks ~control:(Search_control.start Search_control.default)
        ~dependencies:(Array.make tasks []) ~prepare ~successful:(fun () -> true) ~complete:(fun _ _ -> ())
        ~publish:(fun _ _ -> ());
      check "every task ran at once" (Atomic.get entered = tasks));
  run "a worker reacquires capacity after a blocking wait" (fun () ->
      let limit = (Theory_scheduler.usage ()).limit in
      let tasks = limit + 1 in
      let entered = Atomic.make 0 and returning = Atomic.make false in
      let resumed = Atomic.make false and release = Atomic.make false in
      let observed = Atomic.make 0 in
      let prepare index control =
        ignore (Atomic.fetch_and_add entered 1);
        if index = 0 then (
          Theory_scheduler.blocking (fun () ->
              await control (fun () -> Atomic.get entered = tasks);
              Atomic.set returning true);
          Atomic.set observed (Theory_scheduler.usage ()).running;
          Atomic.set resumed true)
        else await control (fun () -> Atomic.get release) in
      let load = Domain.spawn (fun () ->
          Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:tasks
            ~control:(Search_control.start Search_control.default) ~dependencies:(Array.make tasks [])
            ~prepare ~successful:(fun () -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ())) in
      let control = Search_control.start Search_control.default in
      await control (fun () -> Atomic.get returning);
      (* Once the scheduler counts the worker as resuming, it is waiting for a
         core, which the other tasks hold until they are released; a worker
         that resumed at once would be seen to have resumed instead. *)
      await control (fun () -> (Theory_scheduler.usage ()).resuming = 1 || Atomic.get resumed);
      let resumed_early = Atomic.get resumed in
      Atomic.set release true;
      Domain.join load;
      check "a resumed worker waits while all capacity is occupied" (not resumed_early);
      check "the resumed worker runs within the limit" (Atomic.get observed <= limit));
  run "under memory pressure no task starts beside a running one, and work resumes in parallel once it ends" (fun () ->
      (* Live data is held at seven eighths of a budget made for it: beyond
         the three quarters that are pressure, and short of the whole that
         is exhaustion, by more than these tasks allocate. Removing the
         budget ends the pressure. *)
      let previous = (Runtime_memory.usage ()).limit_bytes in
      let restore () = Runtime_memory.configure ~mebibytes:(Option.fold ~none:0 ~some:(fun bytes -> bytes / 1048576) previous) in
      let ballast = Bytes.make (128 * 1048576) 'b' in
      Gc.full_major ();
      let live = (Runtime_memory.usage ()).live_bytes in
      Fun.protect ~finally:restore (fun () ->
          let limit = (Theory_scheduler.usage ()).limit in
          Runtime_memory.configure ~mebibytes:(live / 1048576 * 8 / 7 + 1);
          check "a pressured pool admits one task" ((Theory_scheduler.usage ()).admitting = 1);
          let tasks = 3 in
          let active = Atomic.make 0 and peak = Atomic.make 0 and entered = Atomic.make 0 in
          let held = Atomic.make (-1) in
          let prepare index control =
            let n = Atomic.fetch_and_add active 1 + 1 in
            let rec record () = let old = Atomic.get peak in
              if old < n && not (Atomic.compare_and_set peak old n) then record () in
            record ();
            ignore (Atomic.fetch_and_add entered 1);
            if index = 0 then (
              (* Every other task is queued, and none can start while this
                 one runs; then the pressure ends. *)
              await control (fun () -> (Theory_scheduler.usage ()).queued = tasks - 1);
              (* Time for a pool that ignored the pressure to start them;
                 one that heeds it never does, however long it is given. *)
              Unix.sleepf 0.02;
              Atomic.set held (Atomic.get peak);
              Runtime_memory.configure ~mebibytes:0)
            else
              (* The rest can only both enter if they run at once. *)
              await control (fun () -> Atomic.get entered = tasks);
            ignore (Atomic.fetch_and_add active (-1)) in
          Theory_scheduler.run ~priority:(fun index -> tasks - index) ~ready:(fun _ -> None) ~independent:false ~jobs:tasks
            ~control:(Search_control.start Search_control.default) ~dependencies:(Array.make tasks [])
            ~prepare ~successful:(fun () -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ());
          check "the first task ran alone while the others waited" (Atomic.get held = 1);
          check "every task ran" (Atomic.get entered = tasks);
          check "without pressure the pool admits its limit" ((Theory_scheduler.usage ()).admitting = limit);
          check "once the pressure ended the waiting tasks ran together" (Atomic.get peak >= 2));
      ignore (Sys.opaque_identity ballast));
  run "a footprint beyond its relief threshold holds no task back" (fun () ->
      (* A server that retains much of physical memory has a pressured
         footprint for as long as it holds it, which no task's ending
         relieves, nor does a footprint at the danger threshold, beyond
         live data: the pool still runs its limit of tasks at once. The
         footprint injected is half of a physical memory far beyond this
         process's live data, with no budget. Each task waits for all to
         have begun, which they can only if they run together. *)
      let previous = (Runtime_memory.usage ()).limit_bytes in
      let restore () =
        Runtime_memory.install_host ~physical_bytes:0 ~footprint:(fun () -> 0) ~available:(fun () -> 0);
        Runtime_memory.configure ~mebibytes:(Option.fold ~none:0 ~some:(fun bytes -> bytes / 1048576) previous) in
      Fun.protect ~finally:restore (fun () ->
          Runtime_memory.configure ~mebibytes:0;
          let physical = 1_000_000_000_000 in
          Runtime_memory.install_host ~physical_bytes:physical ~footprint:(fun () -> physical / 2) ~available:(fun () -> 0);
          let limit = (Theory_scheduler.usage ()).limit in
          check "the footprint is pressured" (Runtime_memory.footprint_pressured ());
          check "the footprint is not dangerous" (not (Runtime_memory.footprint_dangerous ()));
          check "the pool admits its limit" ((Theory_scheduler.usage ()).admitting = limit);
          let entered = Atomic.make 0 in
          let prepare _ control =
            ignore (Atomic.fetch_and_add entered 1);
            await control (fun () -> Atomic.get entered = limit) in
          Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:limit
            ~control:(Search_control.start Search_control.default) ~dependencies:(Array.make limit [])
            ~prepare ~successful:(fun () -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ());
          check "every task ran at once" (Atomic.get entered = limit);
          Runtime_memory.install_host ~physical_bytes:physical ~footprint:(fun () -> physical / 100 * 80) ~available:(fun () -> 0);
          check "a footprint at the danger threshold is dangerous" (Runtime_memory.footprint_dangerous ());
          check "a dangerous footprint holds no task back" ((Theory_scheduler.usage ()).admitting = limit);
          let live = (Runtime_memory.usage ()).estimated_live_bytes in
          Runtime_memory.install_host ~physical_bytes:(live / 4) ~footprint:(fun () -> 0) ~available:(fun () -> 0);
          check "live data near exhausting the host admits one task" ((Theory_scheduler.usage ()).admitting = 1)));
  run "work held back by live data near exhausting the host starts as soon as it recedes" (fun () ->
      (* The live data recedes, as a collection finds it, while the one task
         admitted still runs: the queued tasks start beside it, rather than
         when it ends, which for a long check is minutes later. The first
         waits, bounded, for the others to begin, which they can only while
         it runs if the receding live data admitted them. Physical memory of
         a quarter of the live data a full collection finds puts it beyond
         all of it, which the collection a held-back worker requests to
         confirm it does not undo; a hundred times as much, at a hundredth. *)
      let previous = (Runtime_memory.usage ()).limit_bytes in
      let restore () =
        Runtime_memory.install_host ~physical_bytes:0 ~footprint:(fun () -> 0) ~available:(fun () -> 0);
        Runtime_memory.configure ~mebibytes:(Option.fold ~none:0 ~some:(fun bytes -> bytes / 1048576) previous) in
      Fun.protect ~finally:restore (fun () ->
          Runtime_memory.configure ~mebibytes:0;
          Gc.full_major ();
          let live = (Runtime_memory.usage ()).live_bytes in
          Runtime_memory.install_host ~physical_bytes:(live / 4) ~footprint:(fun () -> 0) ~available:(fun () -> 0);
          let tasks = 3 in
          let entered = Atomic.make 0 and alone = Atomic.make false in
          let prepare index control =
            ignore (Atomic.fetch_and_add entered 1);
            if index = 0 then (
              await control (fun () -> (Theory_scheduler.usage ()).queued = tasks - 1);
              (* Long enough for idle workers to stop looking and wait. *)
              Unix.sleepf 0.05;
              Atomic.set alone (Atomic.get entered = 1);
              Runtime_memory.install_host ~physical_bytes:(live * 100) ~footprint:(fun () -> 0) ~available:(fun () -> 0);
              let deadline = patient_deadline () in
              while Atomic.get entered < tasks do
                Search_control.poll control;
                if Deadline.expired deadline then failwith "the others never started beside the first task";
                Unix.sleepf 0.001
              done) in
          Theory_scheduler.run ~priority:(fun index -> tasks - index) ~ready:(fun _ -> None) ~independent:false ~jobs:tasks
            ~control:(Search_control.start Search_control.default) ~dependencies:(Array.make tasks [])
            ~prepare ~successful:(fun () -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ());
          check "the first task ran alone while live data was near exhausting the host" (Atomic.get alone);
          check "every task ran" (Atomic.get entered = tasks)));
  (* Keep the pool at one worker while testing its queue order. A fixed
     footprint above the host backstop is independent of heap sampling. *)
  let under_pressure action =
    let physical = 1_000_000_000_000 in
    let restore () =
      Runtime_memory.install_host ~physical_bytes:0 ~footprint:(fun () -> 0) ~available:(fun () -> 0) in
    Fun.protect ~finally:restore (fun () ->
        Runtime_memory.install_host ~physical_bytes:physical
          ~footprint:(fun () -> physical / 10 * 9) ~available:(fun () -> 0);
        if (Theory_scheduler.usage ()).admitting <> 1 then failwith "the pressure fixture must admit one task";
        action ()) in
  (* The order tasks start in, and a load of [tasks] independent tasks
     named [name], the first held until [release] when [hold]. *)
  let started = ref [] and order = Mutex.create () in
  let record name = Mutex.protect order (fun () -> started := name :: !started) in
  let starts () = Mutex.protect order (fun () -> List.rev !started) in
  let load ?release name tasks = Domain.spawn (fun () ->
      Theory_scheduler.run ~priority:(fun index -> tasks - index) ~ready:(fun _ -> None) ~independent:false ~jobs:tasks
        ~control:(Search_control.start Search_control.default) ~dependencies:(Array.make tasks [])
        ~prepare:(fun index local ->
            record (Printf.sprintf "%s %d" name index);
            match release with
            | Some release when index = 0 -> await local (fun () -> Atomic.get release)
            | Some _ | None -> ())
        ~successful:(fun () -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ())) in
  run "under memory pressure a check goes before helpers queued after it, and a helper takes a slot no check wants" (fun () ->
      (* Unrestrained, helpers go ahead of every check. Here a check holds
         the one slot while another check and then a helper are queued: the
         check goes next, and the helper once no check is left, rather than
         the slot sitting empty while the helper's caller works on. *)
      under_pressure (fun () ->
          started := [];
          let control = Search_control.start Search_control.default in
          let release = Atomic.make false and finished = Atomic.make false in
          let checks = load ~release "check" 2 in
          await control (fun () -> let use = Theory_scheduler.usage () in use.running = 1 && use.queued = 1);
          let caller = Domain.spawn (fun () ->
              let owner = Domain.self () in
              Theory_scheduler.assist ~jobs:2 ~control:(Search_control.start Search_control.default) (fun local ->
                  if Domain.self () <> owner then record "helper" else await local (fun () -> Atomic.get finished))) in
          await control (fun () -> (Theory_scheduler.usage ()).queued = 2);
          Atomic.set release true;
          Domain.join checks;
          await control (fun () -> List.mem "helper" (starts ()));
          Atomic.set finished true;
          Domain.join caller;
          check "the queued check started before the helper, which started once no check waited"
            (starts () = ["check 0"; "check 1"; "helper"])));
  run "under memory pressure no queued task is overtaken twice by work queued after it, and none starves" (fun () ->
      (* Three operations' loads queue interleaved behind the one slot: a
         backlog of four, then a load of three, and, once the backlog's
         second task has started, a load of two. Each task holds the slot
         until the test lets it go. The newcomers still get their first
         task ahead of the backlog's tail, but every task is overtaken by at
         most one task queued after it: by turns alone, the backlog's last
         task, and the second load's, would wait for two of the newcomers'
         each, and a backlog's tail for every load arriving meanwhile. *)
      under_pressure (fun () ->
          let control = Search_control.start Search_control.default in
          let lock = Mutex.create () and begun = ref [] and released = Atomic.make 0 in
          let started () = Mutex.protect lock (fun () -> List.rev !begun) in
          let load name tasks = Domain.spawn (fun () ->
              Theory_scheduler.within (Theory_scheduler.awaited ()) (fun () ->
                  Theory_scheduler.run ~priority:(fun index -> tasks - index) ~ready:(fun _ -> None) ~independent:false
                    ~jobs:tasks ~control:(Search_control.start Search_control.default)
                    ~dependencies:(Array.make tasks [])
                    ~prepare:(fun index local ->
                        let position = Mutex.protect lock (fun () ->
                            begun := Printf.sprintf "%s %d" name index :: !begun; List.length !begun) in
                        await local (fun () -> Atomic.get released >= position))
                    ~successful:(fun () -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ()))) in
          let release () = Atomic.incr released in
          let first = load "first" 4 in
          await control (fun () -> let use = Theory_scheduler.usage () in use.running = 1 && use.queued = 3);
          let second = load "second" 3 in
          await control (fun () -> (Theory_scheduler.usage ()).queued = 6);
          release ();
          await control (fun () -> List.length (started ()) = 2);
          let third = load "third" 2 in
          await control (fun () -> (Theory_scheduler.usage ()).queued = 7);
          check "the oldest queued task's age is reported" ((Theory_scheduler.usage ()).oldest_queued_seconds > 0.);
          for _ = 1 to 8 do release () done;
          List.iter Domain.join [first; second; third];
          let order = started () in
          (* The tasks in the order they were queued: each load queues all
             its tasks at once, most urgent first. *)
          let queued = ["first 0"; "first 1"; "first 2"; "first 3"; "second 0"; "second 1"; "second 2"; "third 0"; "third 1"] in
          let rec index_of name position = function
            | [] -> failwith ("an unknown task " ^ name)
            | next :: rest -> if next = name then position else index_of name (position + 1) rest in
          let arrival name = index_of name 0 queued in
          let overtaken name =
            let rec before = function [] -> [] | next :: rest -> if next = name then [] else next :: before rest in
            List.length (List.filter (fun other -> arrival other > arrival name) (before order)) in
          check_eq "every task ran once" ~show:(String.concat ", ") queued (List.sort_uniq compare order);
          List.iter (fun name ->
              check (Printf.sprintf "%s was overtaken by %d tasks queued after it in %s" name (overtaken name)
                       (String.concat ", " order)) (overtaken name <= 1)) queued;
          check_eq "a newcomer's first task still precedes the backlog's tail, and the overtaken go next"
            ~show:(String.concat ", ")
            ["first 0"; "first 1"; "second 0"; "first 2"; "first 3"; "third 0"; "second 1"; "second 2"; "third 1"] order));
  run "nested blocking waits release a worker only once" (fun () ->
      let entered = Atomic.make 0 and release = Atomic.make false and observed = Atomic.make (-1) in
      let prepare index control =
        ignore (Atomic.fetch_and_add entered 1);
        await control (fun () -> Atomic.get entered = 2);
        if index = 0 then
          Fun.protect ~finally:(fun () -> Atomic.set release true) (fun () ->
              Theory_scheduler.blocking (fun () ->
                  Theory_scheduler.blocking (fun () ->
                      Atomic.set observed (Theory_scheduler.usage ()).running)))
        else await control (fun () -> Atomic.get release) in
      Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:2
        ~control:(Search_control.start Search_control.default) ~dependencies:(Array.make 2 [])
        ~prepare ~successful:(fun () -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ());
      check "only the other worker is counted" (Atomic.get observed = 1));
  run "each task has its own allowance, whatever the caller's budget" (fun () ->
      let control = Search_control.start {Search_control.default with max_steps = 37} in
      let used = ref [] in
      let prepare _ control = for _ = 1 to 100 do Search_control.step control done; Search_control.used control in
      Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:4 ~control ~dependencies:(Array.make 8 [])
        ~prepare ~successful:(fun _ -> true) ~complete:(fun _ n -> used := n :: !used) ~publish:(fun _ _ -> ());
      check "tasks neither share nor draw on the caller's budget"
        (!used = List.init 8 (fun _ -> 100) && Search_control.used control = 0));
  run "later failure waits for canonical earlier failure" (fun () ->
      let second = Atomic.make false and reached = ref [] in
      let control = Search_control.start Search_control.default in
      let prepare index control =
        if index = 0 then await control (fun () -> Atomic.get second);
        index in
      let selected = ref None in
      (try Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:2 ~control ~dependencies:[|[]; []; [1]|]
          ~prepare ~successful:(fun result -> if result = 1 then Atomic.set second true; false) ~complete:(fun _ _ -> ())
          ~publish:(fun index _ -> reached := index :: !reached; selected := Some index; raise Exit)
       with Exit -> ());
      check "first canonical failure selected" (!selected = Some 0 && !reached = [0]));
  run "trace exceptions cancel and join active work" (fun () ->
      let active = Atomic.make 0 in
      let control = Search_control.start {Search_control.default with trace = Some (fun _ -> raise Exit)} in
      let prepare _ control =
        ignore (Atomic.fetch_and_add active 1);
        Fun.protect ~finally:(fun () -> ignore (Atomic.fetch_and_add active (-1))) (fun () ->
            Search_control.report control ~engine:"test" "raise on coordinator";
            while true do Search_control.poll control; Unix.sleepf 0.001 done) in
      let raised = try
          Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:2 ~control ~dependencies:[|[]; []|]
            ~prepare ~successful:(fun _ -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ()); false
        with Exit -> true in
      check "exception propagated after all workers exited" (raised && Atomic.get active = 0));
  run "sequential work stays on the caller" (fun () ->
      let owner = Domain.self () and same = ref true in
      Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:1 ~control:(Search_control.start Search_control.default)
        ~dependencies:[|[]; [0]|] ~prepare:(fun _ _ -> Domain.self ()) ~successful:(fun _ -> true)
        ~complete:(fun _ domain -> same := !same && domain = owner) ~publish:(fun _ _ -> ());
      check "no worker domain for jobs one" !same);
  run "a failure stops its dependants and later work, publishing what finished before it" (fun () ->
      List.iter (fun jobs ->
          let published = ref [] and descendant = Atomic.make false and sibling = Atomic.make false in
          Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs ~control:(Search_control.start Search_control.default)
            ~dependencies:[|[]; []; [0]|] ~prepare:(fun index control ->
              if index = 0 && jobs > 1 then await control (fun () -> Atomic.get sibling);
              if index = 2 then Atomic.set descendant true; index)
            ~successful:(fun result -> result <> 0) ~complete:(fun index _ -> if index = 1 then Atomic.set sibling true)
            ~publish:(fun index _ -> published := index :: !published);
          (* With two jobs the sibling finishes before the failure, and is
             published as it finishes. *)
          check (Printf.sprintf "the failure and the work finished before it are published with %d jobs" jobs)
            (List.rev !published = if jobs = 1 then [0] else [1; 0]);
          check (Printf.sprintf "the failed descendant never runs with %d jobs" jobs) (not (Atomic.get descendant))) [1; 2]);
  run "independent failures skip only their dependants" (fun () ->
      List.iter (fun jobs ->
          let published = ref [] and prepared = ref [] in
          Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:true ~jobs ~control:(Search_control.start Search_control.default)
            ~dependencies:[|[]; [0]; []; [1; 2]; [2]|]
            ~prepare:(fun index -> prepared := index :: !prepared; fun _ -> index)
            ~successful:(fun result -> result <> 0) ~complete:(fun _ _ -> ())
            ~publish:(fun index _ -> published := index :: !published);
          let published = List.rev !published in
          let position index = List.find_index (( = ) index) published in
          check (Printf.sprintf "the failure and independent work are published with %d jobs" jobs)
            (List.sort compare published = [0; 2; 4]);
          check (Printf.sprintf "work is published after its dependencies with %d jobs" jobs)
            (position 2 < position 4);
          check (Printf.sprintf "the downward closure of the failure is never prepared with %d jobs" jobs)
            (List.sort compare !prepared = [0; 2; 4])) [1; 2]);
  run "an independent result is published while an earlier position still runs" (fun () ->
      (* The first position finishes only once the last, above the second,
         is published: a theory still running, beneath none of the others,
         such as one that priority dispatched late, must not hold back the
         publication of everything after it in canonical order. *)
      let last = Atomic.make false and published = ref [] in
      Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:true ~jobs:2
        ~control:(Search_control.start Search_control.default) ~dependencies:[|[]; []; [1]|]
        ~prepare:(fun index control -> if index = 0 then await control (fun () -> Atomic.get last); index)
        ~successful:(fun _ -> true) ~complete:(fun _ _ -> ())
        ~publish:(fun index _ -> published := index :: !published; if index = 2 then Atomic.set last true);
      check "later work is published before the earlier position finishes" (List.rev !published = [1; 2; 0]));
  run "a cancelled load still publishes the work it finished" (fun () ->
      List.iter (fun jobs ->
          (* The first position never finishes, so with two jobs its
             independent siblings finish behind it in canonical order; with
             one, the load is cancelled as soon as the first task returns. *)
          let stop = Atomic.make false and published = ref [] in
          let control = Search_control.start {Search_control.default with cancelled = (fun () -> Atomic.get stop)} in
          let dependencies = if jobs = 1 then [|[]; [0]|] else [|[]; []; [1]; [0]|] in
          let prepare index control =
            if jobs = 1 then Atomic.set stop true
            else if index = 0 then while true do Search_control.poll control; Unix.sleepf 0.001 done;
            index in
          let complete index _ = if jobs > 1 && index = 2 then Atomic.set stop true in
          let cancelled = match Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs ~control ~dependencies ~prepare
                                  ~successful:(fun _ -> true) ~complete
                                  ~publish:(fun index _ -> published := index :: !published) with
            | () -> false
            | exception Search_control.Cancelled -> true in
          check (Printf.sprintf "the load is cancelled with %d jobs" jobs) cancelled;
          check (Printf.sprintf "finished work whose dependencies were published is published with %d jobs" jobs)
            (List.rev !published = if jobs = 1 then [0] else [1; 2])) [1; 2]);
  run "a cancelled load whose tasks wait for a core returns at once" (fun () ->
      (* One load holds every core until released; a second, whose tasks
         can only queue behind it, is cancelled.  It must return then, not
         when a core comes free. *)
      let limit = (Theory_scheduler.usage ()).limit in
      let entered = Atomic.make 0 and released = Atomic.make false in
      let holding _ control =
        ignore (Atomic.fetch_and_add entered 1);
        await control (fun () -> Atomic.get released) in
      let holder = Domain.spawn (fun () ->
          Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:limit ~control:(Search_control.start Search_control.default)
            ~dependencies:(Array.make limit []) ~prepare:holding ~successful:(fun () -> true)
            ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ())) in
      let control = Search_control.start Search_control.default in
      await control (fun () -> Atomic.get entered = limit);
      let stop = Atomic.make false and ran = Atomic.make false and returned = Atomic.make None in
      let waiting = Domain.spawn (fun () ->
          let outcome = match Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:2
              ~control:(Search_control.start {Search_control.default with cancelled = (fun () -> Atomic.get stop)})
              ~dependencies:[|[]; []|] ~prepare:(fun _ _ -> Atomic.set ran true) ~successful:(fun () -> true)
              ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ()) with
            | () -> "finished"
            | exception Search_control.Cancelled -> "cancelled" in
          Atomic.set returned (Some outcome)) in
      await control (fun () -> (Theory_scheduler.usage ()).queued = 2);
      Atomic.set stop true;
      let deadline = patient_deadline () in
      while Option.is_none (Atomic.get returned) && not (Deadline.expired deadline) do Unix.sleepf 0.001 done;
      let outcome = Atomic.get returned in
      let remaining = (Theory_scheduler.usage ()).queued in
      Atomic.set released true;
      Domain.join waiting;
      Domain.join holder;
      check "the waiting load returns while the cores are still held" (Option.is_some outcome);
      check "it returns cancelled" (outcome = Some "cancelled");
      check "cancelled tasks release their queue ownership immediately" (remaining = 0);
      check "its queued tasks never run" (not (Atomic.get ran)));
  run "results at hand finish a load while other loads hold every core" (fun () ->
      (* A chain of tasks, each depending on the one before, as theories
         unchanged since they were checked are: their results are at hand,
         and the load must finish without a worker while another load holds
         every core.  Taken through the pool, each would wait for a core in
         turn. *)
      let limit = (Theory_scheduler.usage ()).limit in
      let entered = Atomic.make 0 and released = Atomic.make false in
      let holding _ control =
        ignore (Atomic.fetch_and_add entered 1);
        await control (fun () -> Atomic.get released) in
      let holder = Domain.spawn (fun () ->
          Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:limit ~control:(Search_control.start Search_control.default)
            ~dependencies:(Array.make limit []) ~prepare:holding ~successful:(fun () -> true)
            ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ())) in
      let control = Search_control.start Search_control.default in
      await control (fun () -> Atomic.get entered = limit);
      let chain = 50 in
      let prepared = Atomic.make false and published = ref [] and returned = Atomic.make false in
      let warm = Domain.spawn (fun () ->
          Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun index -> Some index) ~independent:false ~jobs:2 ~control:(Search_control.start Search_control.default)
            ~dependencies:(Array.init chain (fun index -> if index = 0 then [] else [index - 1]))
            ~prepare:(fun _ _ -> Atomic.set prepared true; -1) ~successful:(fun _ -> true)
            ~complete:(fun _ _ -> ()) ~publish:(fun index result -> published := (index, result) :: !published);
          Atomic.set returned true) in
      let deadline = patient_deadline () in
      while not (Atomic.get returned) && not (Deadline.expired deadline) do Unix.sleepf 0.001 done;
      let finished = Atomic.get returned in
      Atomic.set released true;
      Domain.join warm;
      Domain.join holder;
      check "the load finishes while the cores are still held" finished;
      check "nothing is prepared for a worker" (not (Atomic.get prepared));
      check "every result is published, in canonical order" (List.rev !published = List.init chain (fun index -> (index, index))));
  run "results at hand are probed by priority, a few at a time between publications" (fun () ->
      (* A library of unchanged theories must not be held whole before the
         first is published: each result stands for a theory's checked
         environment. *)
      let tasks = 200 in
      let probed = ref [] and unpublished = ref 0 and most = ref 0 in
      Theory_scheduler.run ~priority:(fun index -> index) ~ready:(fun index ->
          probed := index :: !probed; incr unpublished; most := max !most !unpublished; Some index)
        ~independent:false ~jobs:2 ~control:(Search_control.start Search_control.default)
        ~dependencies:(Array.make tasks []) ~prepare:(fun _ _ -> -1) ~successful:(fun _ -> true)
        ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> decr unpublished);
      check "every task was probed once, the highest priority first" (List.rev !probed = List.init tasks (fun index -> tasks - 1 - index));
      check (Printf.sprintf "at most a batch is held before publication (%d)" !most) (!most <= 16));
  run "the pool runs awaited work first, then the loads of a class in turn, whatever their priorities" (fun () ->
      (* Every core is held, each by a task of its own; a speculative load
         queues work of priority 1, another work of priority 5, and an
         awaited load then work of priority 0.  The one core freed takes the
         awaited work first, and then the speculative loads in turn, the
         first queued first: one load's priorities are not another's. *)
      let limit = (Theory_scheduler.usage ()).limit in
      let entered = Atomic.make 0 and freed = Atomic.make 0 and started = ref [] and lock = Mutex.create () in
      let holding index control =
        ignore (Atomic.fetch_and_add entered 1);
        await control (fun () -> Atomic.get freed > index) in
      let holder = Domain.spawn (fun () ->
          Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:limit
            ~control:(Search_control.start Search_control.default)
            ~dependencies:(Array.make limit []) ~prepare:holding ~successful:(fun () -> true)
            ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ())) in
      let control = Search_control.start Search_control.default in
      await control (fun () -> Atomic.get entered = limit);
      let queue_one ~awaited level = Domain.spawn (fun () ->
          let load () =
            Theory_scheduler.run ~priority:(fun _ -> level) ~ready:(fun _ -> None) ~independent:false ~jobs:2
              ~control:(Search_control.start Search_control.default) ~dependencies:[|[]; []|]
              ~prepare:(fun _ _ -> Mutex.protect lock (fun () -> started := level :: !started)) ~successful:(fun () -> true)
              ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ()) in
          if awaited then Theory_scheduler.within (Theory_scheduler.awaited ()) load else load ()) in
      let low = queue_one ~awaited:false 1 in
      await control (fun () -> (Theory_scheduler.usage ()).queued = 2);
      let high = queue_one ~awaited:false 5 in
      await control (fun () -> (Theory_scheduler.usage ()).queued = 4);
      let urgent = queue_one ~awaited:true 0 in
      await control (fun () -> (Theory_scheduler.usage ()).queued = 6);
      ignore (Atomic.fetch_and_add freed 1);
      (* One core is free, so the queue drains one task at a time in its order. *)
      await control (fun () -> Mutex.protect lock (fun () -> List.length !started) = 6);
      let order = Mutex.protect lock (fun () -> List.rev !started) in
      Atomic.set freed limit;
      List.iter Domain.join [ urgent; high; low; holder ];
      check "the core freed goes to awaited work, then to each load in turn" (order = [0; 0; 1; 5; 1; 5]));
  run "a small load's work waits for at most one task of a load with an urgent backlog" (fun () ->
      (* Every core is held, each by a task of its own.  An awaited load with
         a backlog of the most urgent work queues all its jobs allow, and
         then another awaited load queues two tasks of the least priority,
         as a research request's root queues behind the editor's check of
         the whole library.  On the one core freed, each of the small load's
         tasks waits for at most one of the backlog's; ordered by priority
         across loads, they would wait for all of it. *)
      let limit = (Theory_scheduler.usage ()).limit in
      let entered = Atomic.make 0 and freed = Atomic.make 0 and started = ref [] and lock = Mutex.create () in
      let holding index control =
        ignore (Atomic.fetch_and_add entered 1);
        await control (fun () -> Atomic.get freed > index) in
      let holder = Domain.spawn (fun () ->
          Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:limit
            ~control:(Search_control.start Search_control.default)
            ~dependencies:(Array.make limit []) ~prepare:holding ~successful:(fun () -> true)
            ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ())) in
      let control = Search_control.start Search_control.default in
      await control (fun () -> Atomic.get entered = limit);
      let queue_load ~name ~priority ~jobs ~tasks = Domain.spawn (fun () ->
          Theory_scheduler.within (Theory_scheduler.awaited ()) (fun () ->
              Theory_scheduler.run ~priority:(fun _ -> priority) ~ready:(fun _ -> None) ~independent:false ~jobs
                ~control:(Search_control.start Search_control.default) ~dependencies:(Array.make tasks [])
                ~prepare:(fun _ _ -> Mutex.protect lock (fun () -> started := name :: !started))
                ~successful:(fun () -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ()))) in
      let jobs = 4 in
      let backlog = queue_load ~name:"backlog" ~priority:max_int ~jobs ~tasks:(3 * jobs) in
      await control (fun () -> (Theory_scheduler.usage ()).queued = jobs);
      let small = queue_load ~name:"small" ~priority:0 ~jobs:2 ~tasks:2 in
      await control (fun () -> (Theory_scheduler.usage ()).queued = jobs + 2);
      ignore (Atomic.fetch_and_add freed 1);
      await control (fun () -> Mutex.protect lock (fun () -> List.length !started) = 3 * jobs + 2);
      let order = Mutex.protect lock (fun () -> List.rev !started) in
      Atomic.set freed limit;
      List.iter Domain.join [ small; backlog; holder ];
      check_eq "the backlog and the small load take turns on the core freed" ~show:(String.concat ", ")
        ["backlog"; "small"; "backlog"; "small"] (List.filteri (fun index _ -> index < 4) order));
  run "a load dispatches its highest priority first, and canonically among equals" (fun () ->
      let dispatched priority dependencies =
        let order = ref [] in
        Theory_scheduler.run ~priority ~ready:(fun _ -> None) ~independent:false ~jobs:2
          ~control:(Search_control.start Search_control.default) ~dependencies
          ~prepare:(fun index -> order := index :: !order; fun _ -> index) ~successful:(fun _ -> true)
          ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ());
        List.rev !order in
      check "the highest priority first" (dispatched (fun index -> index) (Array.make 5 []) = [4; 3; 2; 1; 0]);
      check "canonical order among equals" (dispatched (fun index -> index / 2) (Array.make 5 []) = [4; 2; 3; 0; 1]);
      (* The longest chain of dependants above each task: 1 heads 1 < 2 < 3. *)
      let heights = [|0; 2; 1; 0|] in
      check "the head of the critical path before an earlier leaf"
        (dispatched (Array.get heights) [|[]; []; [1]; [2]|] = [1; 0; 2; 3]));
  run "a task in a blocking wait does not hold one of its load's jobs" (fun () ->
      (* Two jobs: the first task waits, blocking, for the third to begin, and
         the second waits for it too, but on the processor.  The third can
         only be dispatched in the first one's place. *)
      let third = Atomic.make false in
      let prepare index control =
        let begun () = await control (fun () -> Atomic.get third) in
        match index with
        | 0 -> Theory_scheduler.blocking begun
        | 1 -> begun ()
        | _ -> Atomic.set third true in
      Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:2
        ~control:(Search_control.start Search_control.default) ~dependencies:(Array.make 3 [])
        ~prepare ~successful:(fun () -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ());
      check "the blocked task's place went to the third" (Atomic.get third));
  run "work a result makes ready is dispatched before the result is published" (fun () ->
      let prepared = Atomic.make false and early = ref false in
      Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:2
        ~control:(Search_control.start Search_control.default) ~dependencies:[|[]; [0]|]
        ~prepare:(fun index -> if index = 1 then Atomic.set prepared true; fun _ -> index)
        ~successful:(fun _ -> true) ~complete:(fun _ _ -> ())
        ~publish:(fun index _ -> if index = 0 then early := Atomic.get prepared);
      check "the dependant was dispatched before its import was published" !early);
  run "serial trace forwarding records once and parallel events cross domains" (fun () ->
      List.iter (fun jobs ->
          let events = ref 0 in
          let control = Search_control.start {Search_control.default with
              trace = Some (fun _ -> incr events)} in
          let outcome, report = Proof_trace.record ~level:Proof_trace.Events
              Proof_trace.Engine "scheduler forwarding" (fun () ->
                Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None)
                  ~independent:false ~jobs ~control ~dependencies:[|[]; []|]
                  ~prepare:(fun index worker ->
                    Search_control.report worker ~engine:"fixture" "one worker event"; index)
                  ~successful:(fun _ -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ())) in
          check "the traced load succeeds" (match outcome with Ok () -> true | Error _ -> false);
          check "the configured callback receives one event per task" (!events = 2);
          check "the coordinator recorder receives each event exactly once"
            (List.length report.root.children = 2)) [1; 2]);
  run "assistance works beside the caller and has ended when it returns" (fun () ->
      let owner = Domain.self () and lock = Mutex.create () in
      let domains = ref [] and entered = Atomic.make 0 and left = Atomic.make 0 and done_ = Atomic.make false in
      let during = ref None in
      let control = Search_control.start Search_control.default in
      Theory_scheduler.assist ~jobs:3 ~control (fun local ->
          Mutex.protect lock (fun () -> domains := Domain.self () :: !domains);
          Atomic.incr entered;
          if Domain.self () = owner then (
            await local (fun () -> Atomic.get entered >= 2);
            during := Some (Theory_scheduler.usage ());
            Atomic.set done_ true)
          else (
            (* A helper keeps working until the caller's work is done, or
               until it is stopped once the caller has returned: one that
               saw the caller's work unfinished just before may be stopped
               without seeing it done. Either way it has ended. *)
            Fun.protect ~finally:(fun () -> Atomic.incr left) (fun () ->
                await local (fun () -> Atomic.get done_ || Atomic.get entered > 3))));
      let domains = List.sort_uniq compare !domains in
      check "the caller works" (List.mem owner domains);
      check "a helper works on a domain of its own" (List.exists (fun domain -> domain <> owner) domains);
      check "no more than the jobs work" (Atomic.get entered <= 3);
      check "every helper that started has ended" (Atomic.get left = Atomic.get entered - 1);
      check "a working helper is counted assisting, not running work"
        (match !during with Some usage -> usage.assisting >= 1 && usage.running = 0 | None -> false);
      check "and is counted no longer once assistance returns" ((Theory_scheduler.usage ()).assisting = 0);
      let calls = ref 0 in
      Theory_scheduler.assist ~jobs:1 ~control (fun _ -> incr calls);
      check "one job is the caller's work alone" (!calls = 1));
  run "assistance never waits for a pool busy with other loads" (fun () ->
      let limit = (Theory_scheduler.usage ()).limit in
      let entered = Atomic.make 0 and released = Atomic.make false in
      let holding _ control = Atomic.incr entered; await control (fun () -> Atomic.get released) in
      let holder = Domain.spawn (fun () ->
          Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:false ~jobs:limit
            ~control:(Search_control.start Search_control.default) ~dependencies:(Array.make limit [])
            ~prepare:holding ~successful:(fun () -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ())) in
      let control = Search_control.start Search_control.default in
      await control (fun () -> Atomic.get entered = limit);
      let owner = Domain.self () and helped = Atomic.make false in
      Theory_scheduler.assist ~jobs:4 ~control (fun _ -> if Domain.self () <> owner then Atomic.set helped true);
      let queued = (Theory_scheduler.usage ()).queued in
      Atomic.set released true;
      Domain.join holder;
      check "the caller finished alone" (not (Atomic.get helped));
      check "its helpers left the queue" (queued = 0));
  run "a helper's failure reaches the caller" (fun () ->
      let owner = Domain.self () and failed = Atomic.make false in
      let control = Search_control.start Search_control.default in
      let raised = match Theory_scheduler.assist ~jobs:2 ~control (fun local ->
          if Domain.self () = owner then await local (fun () -> Atomic.get failed)
          else (Atomic.set failed true; failwith "helper defect")) with
        | () -> None
        | exception Failure message -> Some message in
      check "the helper's defect is raised" (raised = Some "helper defect"));
  run "a load's theories and the helpers they borrow places for share its jobs" (fun () ->
      let active = Atomic.make 0 and peak = Atomic.make 0 and helped = Atomic.make 0 in
      let enter () =
        let n = Atomic.fetch_and_add active 1 + 1 in
        let rec record () = let old = Atomic.get peak in
          if old < n && not (Atomic.compare_and_set peak old n) then record () in
        record () in
      let leave () = ignore (Atomic.fetch_and_add active (-1)) in
      let helper ~wanted control =
        enter ();
        Atomic.incr helped;
        (* Busy until its place is wanted, or a while has passed. *)
        let rec busy count = if count > 0 && wanted () then (Search_control.poll control; Unix.sleepf 0.002; busy (count - 1)) in
        Control_exception.cleanup_first ~finally:leave (fun () -> busy 10) in
      let places = Theory_scheduler.places ~jobs:3 in
      (* Theories of different lengths, the shortest first, so that places
         fall idle as the last short ones finish while the long ones run. *)
      let prepare index _ =
        Theory_scheduler.lend places ~control:(Search_control.start Search_control.default) ~helper (fun ~recruit ->
            enter ();
            Control_exception.cleanup_first ~finally:leave (fun () ->
                for _ = 1 to 5 * (index + 1) do recruit (); Unix.sleepf 0.004 done;
                (* The last waits, however loaded the machine, for a helper. *)
                let deadline = Unix.gettimeofday () +. 30. in
                while index = 5 && Atomic.get helped = 0 && Unix.gettimeofday () < deadline do
                  recruit (); Unix.sleepf 0.004
                done)) in
      Theory_scheduler.run_with_steps ~places ~steps:(fun _ -> Search_control.default.max_steps) ~ready:(fun _ -> None)
        ~priority:(fun index -> - index) ~independent:false ~control:(Search_control.start Search_control.default)
        ~dependencies:(Array.make 6 []) ~prepare ~successful:(fun _ -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ());
      check "theories and helpers never run on more domains than the load's jobs" (Atomic.get peak <= 3);
      check "helpers ran on the places the finished theories left" (Atomic.get helped > 0);
      check "every theory and helper has ended" (Atomic.get active = 0));
  run "a footprint retaining a passed peak drains the pool and compacts before more work starts" (fun () ->
      (* A host far larger than this process, whose footprint is at the
         backstop and is nearly all free space a passed peak retains. *)
      let physical = 1_000_000_000_000 in
      let without_host () = Runtime_memory.install_host ~physical_bytes:0 ~footprint:(fun () -> 0) ~available:(fun () -> 0) in
      Fun.protect ~finally:(fun () ->
          without_host (); Runtime_memory.For_test.serve_in_batch (); Runtime_memory.For_test.forget_compactions ())
        (fun () ->
          Runtime_memory.serve_responsively ();
          Runtime_memory.For_test.forget_compactions ();
          (* Pauses as long as a large heap's: relief then never compacts
             beside recent work, and only the drain can. *)
          Runtime_memory.For_test.predict_long_pauses ();
          let control = Search_control.start Search_control.default in
          let entered = Atomic.make false and release = Atomic.make false and quick = Atomic.make false in
          let load prepare = Theory_scheduler.run ~priority:(fun _ -> 0) ~ready:(fun _ -> None) ~independent:true ~jobs:2
              ~control:(Search_control.start Search_control.default) ~dependencies:(Array.make 2 []) ~prepare
              ~successful:(fun _ -> true) ~complete:(fun _ _ -> ()) ~publish:(fun _ _ -> ()) in
          (* A check under way, started before the footprint grew. *)
          let first = Domain.spawn (fun () -> load (fun index _ ->
              if index = 0 then (Atomic.set entered true; while not (Atomic.get release) do Unix.sleepf 0.001 done)
              else Atomic.set quick true)) in
          await control (fun () -> Atomic.get entered && Atomic.get quick);
          Runtime_memory.install_host ~physical_bytes:physical ~footprint:(fun () -> physical / 100 * 90)
            ~available:(fun () -> physical);
          check "the fixture's footprint restrains work and retains a passed peak"
            (Runtime_memory.pressured () && Runtime_memory.retaining ());
          let before = Runtime_memory.compactions () in
          let seen = Array.make 2 (-1) in
          let second = Domain.spawn (fun () -> load (fun index _ -> seen.(index) <- Runtime_memory.compactions ())) in
          await control (fun () -> let use = Theory_scheduler.usage () in use.draining && use.queued >= 2);
          let use = Theory_scheduler.usage () in
          check "while the check under way runs, the pool drains and admits nothing"
            (use.admitting = 0 && use.running = 1 && Array.for_all (fun compactions -> compactions = -1) seen);
          Atomic.set release true;
          Domain.join first;
          Domain.join second;
          check "the queued checks started only after a compaction"
            (Array.for_all (fun compactions -> compactions = before + 1) seen);
          check "the compaction was the drain's"
            (match (Runtime_memory.pauses ()).latest with
             | Some {compaction = true; cause = Runtime_memory.Drained; _} -> true
             | Some _ | None -> false);
          let use = Theory_scheduler.usage () in
          check "after it, within its rest, the pool admits one check at a time again"
            (not use.draining && use.admitting = 1 && not (Runtime_memory.drain_rested ()))));
  finish ()
