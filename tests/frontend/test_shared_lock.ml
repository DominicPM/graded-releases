(** A shared lock never runs its caller's callbacks under its internal mutex,
    never leaks that mutex when they raise, and never sleeps through a wake
    that arrives while its waiter polls. Each case runs on one domain: the
    waiter is a nested acquisition inside the holder's action, and OCaml's
    mutexes refuse a domain that locks one twice, so a callback run under the
    mutex fails at once instead of hanging. Across domains, each meeting is
    a barrier, never a sleep. *)
open Graded
open Check

(* A barrier for [parties] domains: each [await] returns once all have
   arrived. *)
type barrier = { mutex : Mutex.t; arrived : Condition.t; parties : int; mutable count : int }

let barrier parties = {mutex = Mutex.create (); arrived = Condition.create (); parties; count = 0}

let await barrier =
  Mutex.protect barrier.mutex (fun () ->
      barrier.count <- barrier.count + 1;
      if barrier.count >= barrier.parties then Condition.broadcast barrier.arrived
      else while barrier.count < barrier.parties do Condition.wait barrier.arrived barrier.mutex done)

let () =
  run "owner failures and cancellation restore blocking and attempted acquisition" (fun () ->
      let lock = Shared_lock.create () in
      List.iter (fun error ->
          let action () =
            check "the action runs only after ownership is installed" (Shared_lock.holder lock = Some "failed");
            raise error in
          List.iter (fun invoke ->
              check "the exact owner failure propagates" (try invoke action; false with seen -> seen == error);
              check "failed ownership leaves no permanent holder" (Shared_lock.holder lock = None);
              check "the lock is immediately reusable" (Shared_lock.attempt ~holder:"recovered" lock (fun () -> 17) = Some 17))
            [(fun action -> Shared_lock.with_lock ~poll:ignore ~holder:"failed" lock action);
             (fun action -> ignore (Shared_lock.attempt ~holder:"failed" lock action));
             (fun action -> ignore (Shared_lock.attempt ~nonblocking:true ~holder:"failed" lock action))])
        [Out_of_memory; Search_control.Cancelled; Failure "fixture owner failure"]);

  run "a refused nonblocking attempt cannot clear another owner" (fun () ->
      let lock = Shared_lock.create () in
      Shared_lock.with_lock ~poll:ignore ~holder:"outer" lock (fun () ->
          check "a nested attempt refuses immediately" (Shared_lock.attempt ~holder:"inner" lock (fun () -> failwith "entered") = None);
          check "nonblocking bookkeeping also refuses the current owner" (Shared_lock.attempt ~nonblocking:true ~holder:"inner" lock (fun () -> failwith "entered") = None);
          check "refusal preserves the actual owner" (Shared_lock.holder lock = Some "outer")));

  run "on_wait runs without the mutex and may raise" (fun () ->
      let lock = Shared_lock.create () in
      let seen = ref None in
      Shared_lock.with_lock ~poll:ignore ~holder:"outer" lock (fun () ->
          (match Shared_lock.with_lock ~on_wait:(fun _ -> seen := Shared_lock.holder lock; raise Exit)
                   ~poll:ignore ~holder:"inner" lock (fun () -> ()) with
           | () -> check "the waiter does not take a held lock" false
           | exception Exit -> ());
          check_eq "on_wait can ask who holds the lock" ~show:(Option.value ~default:"none") (Some "outer") !seen;
          check_eq "a raising on_wait leaves the holder" ~show:(Option.value ~default:"none") (Some "outer")
            (Shared_lock.holder lock));
      check "the lock is free once its holder ends" (Shared_lock.holder lock = None);
      check "and can be taken again" (Shared_lock.with_lock ~poll:ignore ~holder:"again" lock (fun () -> true)));

  run "poll runs without the mutex, and a wake while it runs is not missed" (fun () ->
      let lock = Shared_lock.create () in
      let polls = ref 0 in
      (* The first poll wakes the lock; a waiter that slept through it would
         never poll a second time. *)
      let poll () =
        incr polls;
        if !polls = 1 then Shared_lock.wake lock else raise Exit in
      Shared_lock.with_lock ~poll:ignore ~holder:"outer" lock (fun () ->
          match Shared_lock.with_lock ~poll ~holder:"inner" lock (fun () -> ()) with
          | () -> check "the waiter does not take a held lock" false
          | exception Exit -> check_eq "the waiter polled again after the wake" ~show:string_of_int 2 !polls);
      check "the lock is free once its holder ends" (Shared_lock.holder lock = None));

  run "two domains never hold the lock together" (fun () ->
      let lock = Shared_lock.create () in
      let domains = 4 and rounds = 200 in
      let start = barrier domains in
      let inside = Atomic.make 0 and overlaps = Atomic.make 0 and total = ref 0 in
      let worker index () =
        await start;
        for _ = 1 to rounds do
          Shared_lock.with_lock ~poll:ignore ~holder:(string_of_int index) lock (fun () ->
              if Atomic.fetch_and_add inside 1 <> 0 then Atomic.incr overlaps;
              (* Unsynchronised but for the lock: a lost update shows overlap. *)
              total := !total + 1;
              Domain.cpu_relax ();
              Atomic.decr inside)
        done in
      List.iter Domain.join (List.init domains (fun index -> Domain.spawn (worker index)));
      check_eq "no holder found another inside" ~show:string_of_int 0 (Atomic.get overlaps);
      check_eq "every action ran alone" ~show:string_of_int (domains * rounds) !total);

  run "a waiter on another domain is woken by the release" (fun () ->
      let lock = Shared_lock.create () in
      let waiting = barrier 2 in
      let seen = ref None in
      let acquired = Shared_lock.with_lock ~poll:ignore ~holder:"first" lock (fun () ->
          let waiter = Domain.spawn (fun () ->
              Shared_lock.with_lock ~on_wait:(fun current -> seen := Some current; await waiting)
                ~poll:ignore ~holder:"second" lock (fun () -> Shared_lock.holder lock)) in
          (* The waiter has found the lock held before it is released. *)
          await waiting;
          waiter) |> Domain.join in
      check_eq "the waiter saw the holder" ~show:(Option.value ~default:"none") (Some "first") !seen;
      check_eq "and took the lock once it was released" ~show:(Option.value ~default:"none") (Some "second") acquired;
      check "the lock is free again" (Shared_lock.holder lock = None));

  run "a wake from another domain makes a waiter poll" (fun () ->
      let lock = Shared_lock.create () in
      let waiting = barrier 2 in
      let cancelled = Atomic.make false in
      let poll () = if Atomic.get cancelled then raise Exit in
      Shared_lock.with_lock ~poll:ignore ~holder:"holder" lock (fun () ->
          let waiter = Domain.spawn (fun () ->
              match Shared_lock.with_lock ~on_wait:(fun _ -> await waiting) ~poll ~holder:"waiter" lock (fun () -> ()) with
              | () -> false
              | exception Exit -> true) in
          await waiting;
          Atomic.set cancelled true;
          Shared_lock.wake lock;
          check "the woken waiter polled, and gave up without the lock" (Domain.join waiter);
          check_eq "the holder still holds it" ~show:(Option.value ~default:"none") (Some "holder") (Shared_lock.holder lock)));
  finish ()
