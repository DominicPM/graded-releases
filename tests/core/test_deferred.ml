(** A deferred value is computed outside any lock: a computation that forces
    its own value raises [Lazy.Undefined] as a lazy value does, two values
    whose computations force each other on two domains raise it there too
    rather than wait for each other forever, and a domain waiting for
    another's computation still observes its own cancellation. Domains meet
    at barriers, never after a sleep. *)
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
      check "the owner keeps its value" (Domain.join owner = 42 && Deferred.peek deferred = Some 42))
