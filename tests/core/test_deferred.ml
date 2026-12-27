(** A deferred value is computed outside any lock: a computation that forces
    its own value raises [Lazy.Undefined] as a lazy value does, two values
    whose computations force each other on two domains raise it there too
    rather than wait for each other forever, and a domain waiting for
    another's computation still observes its own cancellation. A
    computation charges no work to the proof that forces it, which still
    observes its cancellation within it, and its work is counted as
    uncharged work. Domains meet at barriers, never
    after a sleep. *)
open Graded
open Check

type barrier = { mutex : Mutex.t; arrived : Condition.t; parties : int; mutable count : int }

let barrier parties = {mutex = Mutex.create (); arrived = Condition.create (); parties; count = 0}

let await barrier =
  Mutex.protect barrier.mutex (fun () ->
      barrier.count <- barrier.count + 1;
      if barrier.count >= barrier.parties then Condition.broadcast barrier.arrived
      else while barrier.count < barrier.parties do Condition.wait barrier.arrived barrier.mutex done)

let undefined force = match force () with
  | _ -> false
  | exception Lazy.Undefined -> true

let () =
  run "a computation that forces its own value is undefined" (fun () ->
      let itself = ref None in
      let deferred = Deferred.defer (fun () -> 1 + Deferred.force (Option.get !itself)) in
      itself := Some deferred;
      check "forcing it raises Lazy.Undefined" (undefined (fun () -> Deferred.force deferred));
      check "nothing is kept" (Deferred.peek deferred = None));
  run "values that force each other on two domains are undefined on both" (fun () ->
      let met = barrier 2 in
      let first = ref None and second = ref None in
      let other cell () = await met; 1 + Deferred.force (Option.get !cell) in
      let a = Deferred.defer (other second) and b = Deferred.defer (other first) in
      first := Some a;
      second := Some b;
      let on_b = Domain.spawn (fun () -> undefined (fun () -> Deferred.force b)) in
      let on_a = undefined (fun () -> Deferred.force a) in
      check "the domain forcing the first value finds it undefined" on_a;
      check "the domain forcing the second value finds it undefined" (Domain.join on_b));
  run "a domain waiting for another's computation observes its cancellation" (fun () ->
      let started = barrier 2 and finish = barrier 2 in
      let deferred = Deferred.defer (fun () -> await started; await finish; 42) in
      let owner = Domain.spawn (fun () -> Deferred.force deferred) in
      await started;
      let cancelled = Atomic.make false in
      let observe () = if Atomic.get cancelled then raise Exit in
      let waiter = Domain.spawn (fun () ->
          match Work_budget.with_limit ~steps:max_int ~observe ~poll:observe (fun () -> Deferred.force deferred) with
          | _ -> false
          | exception Exit -> true) in
      Atomic.set cancelled true;
      check "the waiter stops waiting when cancelled" (Domain.join waiter);
      await finish;
      check "the owner keeps its value" (Domain.join owner = 42 && Deferred.peek deferred = Some 42));
  run "a deferred computation is charged to no proof, whichever forces it first" (fun () ->
      let deferred = Deferred.defer (fun () -> Work_budget.charge 1000; 7) in
      let forced () = Work_budget.measured (fun () -> Deferred.force deferred) in
      let first = forced () and again = forced () in
      check "computing the value charges what reading it kept charges" (first = (7, 0) && again = (7, 0));
      let within = Work_budget.with_limit ~steps:10 ~poll:ignore (fun () ->
          Deferred.force (Deferred.defer (fun () -> Work_budget.charge 1000; 8))) in
      check "a small budget does not stop a computation it is not charged" (within = 8));
  run "a deferred computation's work is counted as uncharged work, once" (fun () ->
      let deferred = Deferred.defer (fun () -> Work_budget.charge 1000; Work_budget.uncharged (fun () -> Work_budget.charge 10); 7) in
      let (forced, charged), uncharged = Work_budget.measured_uncharged (fun () ->
          Work_budget.measured (fun () -> Work_budget.charge 3; Deferred.force deferred)) in
      check "the charged work and the uncharged are counted apart, a nested section once"
        ((forced, charged, uncharged) = (7, 3, 1010));
      let (), again = Work_budget.measured_uncharged (fun () -> ignore (Deferred.force deferred)) in
      check "a value kept is not computed again" (again = 0);
      let (inner, outer) = Work_budget.measured_uncharged (fun () ->
          snd (Work_budget.measured_uncharged (fun () -> Work_budget.uncharged (fun () -> Work_budget.charge 5)))) in
      check "an enclosing count counts what a nested count does" ((inner, outer) = (5, 5));
      let stopped = match Work_budget.with_limit ~steps:4 ~poll:ignore (fun () ->
          Work_budget.measured_uncharged (fun () -> Work_budget.uncharged (fun () -> Work_budget.charge 100); Work_budget.charge 10)) with
        | _ -> false
        | exception Work_budget.Exhausted -> true in
      check "counting leaves the budget of the charged work as it was" stopped);
  run "a deferred computation observes the cancellation of the proof that forces it" (fun () ->
      let cancelled = Atomic.make false and charges = Atomic.make 0 in
      let deferred = Deferred.defer (fun () ->
          while true do
            Work_budget.step ();
            if Atomic.fetch_and_add charges 1 = 100 then Atomic.set cancelled true
          done) in
      let observe () = if Atomic.get cancelled then raise Exit in
      let stopped = match Work_budget.with_limit ~steps:max_int ~poll_every:8 ~observe ~poll:observe
                            (fun () -> Deferred.force deferred) with
        | () -> false
        | exception Exit -> true in
      check "the computation stops once its forcer is cancelled" stopped;
      check "nothing is kept" (Deferred.peek deferred = None));
  Check.finish ()
