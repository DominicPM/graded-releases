(** A research pool starts a domain only when no member is idle, keeps at
    most its size of members, retires a member whose work its owner gives up
    on without waiting for that work, and leaves itself unchanged when a
    domain cannot be started. Work is held on gates rather than timed. *)
open Graded_research
open Check
module P = Research_pool

(* A gate that work waits at until it opens. *)
type gate = { mutex : Mutex.t; opened : Condition.t; mutable open_ : bool }

let gate () = {mutex = Mutex.create (); opened = Condition.create (); open_ = false}
let pass gate = Mutex.protect gate.mutex (fun () -> while not gate.open_ do Condition.wait gate.opened gate.mutex done)
let open_gate gate = Mutex.protect gate.mutex (fun () -> gate.open_ <- true; Condition.broadcast gate.opened)

(* Wait, without sleeping, until the condition holds. *)
let await description predicate =
  let deadline = patient_deadline () in
  while not (predicate ()) do
    if Deadline.expired deadline then failwith ("never reached: " ^ description);
    Domain.cpu_relax ()
  done

(* Run [action] while every domain the runtime allows is taken. *)
let with_domains_exhausted action =
  let gate = gate () in
  let rec fill parked = match Domain.spawn (fun () -> pass gate) with
    | domain -> fill (domain :: parked)
    | exception Failure _ -> parked in
  let parked = fill [] in
  Fun.protect ~finally:(fun () -> open_gate gate; List.iter Domain.join parked) action

let run_on pool work = let worker = P.take pool in P.give worker work; worker

let show {P.members; idle; retired; started} = Printf.sprintf "members %d, idle %d, retired %d, started %d" members idle retired started
let usage name pool expected = check_eq name ~show expected (P.usage pool)
let usage_of members idle retired started = {P.members; idle; retired; started}

let () =
  run "work taken one piece at a time runs on one domain, which sets its minor heap once" (fun () ->
      let pool = P.create ~size:2 in
      let heaps = Atomic.make 0 and ran = ref 0 in
      let count = function Graded.Domain_budget.For_test.Before_heap -> Atomic.incr heaps | Before_seed | Before_commit -> () in
      Graded.Domain_budget.For_test.with_startup count (fun () ->
          for _ = 1 to 20 do P.await (run_on pool (fun () -> incr ran)) done);
      check "every piece of work ran" (!ran = 20);
      check_eq "the minor heap was set once" ~show:string_of_int 1 (Atomic.get heaps);
      usage "one member started, idle again" pool (usage_of 1 1 0 1);
      P.release pool;
      usage "release ends the idle member" pool (usage_of 0 0 0 1));

  run "work's exception reaches its awaiter, and its member serves again" (fun () ->
      let pool = P.create ~size:1 in
      let worker = run_on pool (fun () -> raise Exit) in
      check "the exception is raised by await" (match P.await worker with () -> false | exception Exit -> true);
      check "and again by a later await" (match P.await worker with () -> false | exception Exit -> true);
      check "the worker has finished" (P.finished worker);
      P.await (run_on pool ignore);
      usage "the member survives its work's exception" pool (usage_of 1 1 0 1);
      P.release pool);

  run "work beyond the pool's size runs on a domain that ends with it" (fun () ->
      let pool = P.create ~size:1 in
      let held = gate () in
      let first = run_on pool (fun () -> pass held) in
      let beyond = P.take pool in
      usage "the second domain is not a member" pool (usage_of 1 0 1 2);
      P.give beyond ignore;
      P.await beyond;
      P.release pool;
      usage "it has ended and been joined, the member still working" pool (usage_of 0 0 1 2);
      open_gate held;
      P.await first;
      P.release pool;
      usage "everything has ended" pool (usage_of 0 0 0 2));

  run "a retired member leaves at once, is replaced, and ends with its work unawaited" (fun () ->
      let pool = P.create ~size:1 in
      let held = gate () and stuck_ended = Atomic.make false in
      let stuck = run_on pool (fun () -> pass held; Atomic.set stuck_ended true) in
      P.retire stuck;
      P.retire stuck;
      usage "the retired member is no longer the pool's" pool (usage_of 0 0 1 1);
      let ran = ref false in
      P.await (run_on pool (fun () -> ran := true));
      check "a new member takes later work" !ran;
      usage "the replacement is a member" pool (usage_of 1 1 1 2);
      P.release pool;
      usage "release waits for no stuck work" pool (usage_of 0 0 1 2);
      check "the stuck work still runs" (not (Atomic.get stuck_ended) && not (P.finished stuck));
      open_gate held;
      await "the retired domain ends" (fun () -> (P.usage pool).retired = 0);
      check "its work returned" (P.finished stuck && Atomic.get stuck_ended);
      P.release pool;
      P.retire stuck;
      usage "retiring finished work changes nothing" pool (usage_of 0 0 0 2));

  run "a worker put back unused is idle again, or ends beyond the pool's size" (fun () ->
      let pool = P.create ~size:1 in
      let worker = P.take pool in
      P.put_back worker;
      P.await worker;
      usage "the member is idle" pool (usage_of 1 1 0 1);
      invalid_with "a worker put back cannot be given work" "Research_pool.give: the worker has already had work"
        (fun () -> P.give worker ignore);
      let held = gate () in
      let busy = run_on pool (fun () -> pass held) in
      let beyond = P.take pool in
      usage "the domain beyond the pool's size is not a member" pool (usage_of 1 0 1 2);
      P.put_back beyond;
      usage "put back, it ends" pool (usage_of 1 0 0 2);
      P.release pool;
      usage "only the working member is left, retired by release" pool (usage_of 0 0 1 2);
      open_gate held;
      P.await busy;
      P.release pool;
      usage "everything has ended" pool (usage_of 0 0 0 2));

  run "misused workers are refused" (fun () ->
      let pool = P.create ~size:1 in
      let worker = P.take pool in
      invalid_with "await before work" "Research_pool.await: the worker has not been given work" (fun () -> P.await worker);
      invalid_with "retire before work" "Research_pool.retire: the worker has not been given work" (fun () -> P.retire worker);
      P.give worker ignore;
      invalid_with "give twice" "Research_pool.give: the worker has already had work" (fun () -> P.give worker ignore);
      invalid_with "put back after work" "Research_pool.put_back: the worker has been given work" (fun () -> P.put_back worker);
      P.await worker;
      invalid_with "a pool of no members" "a research pool keeps at least one member" (fun () -> P.create ~size:0);
      P.release pool);

  run "a domain that cannot start leaves the pool unchanged" (fun () ->
      let module B = Graded.Domain_budget.For_test in
      let faults = [Out_of_memory; Stack_overflow; Graded.Search_control.Cancelled; Failure "startup"; Sys.Break] in
      List.iter (fun phase -> List.iter (fun fault ->
          let pool = P.create ~size:1 in
          let hook current = if current = phase then raise fault in
          (* An empty pool starts a member; a full one, a domain beyond it. *)
          check "a new member's startup fault is raised exactly"
            (match B.with_startup hook (fun () -> P.take pool) with
             | _ -> false | exception error -> error == fault);
          usage "a failed member start counts nothing" pool (usage_of 0 0 0 0);
          let held = gate () in
          let busy = run_on pool (fun () -> pass held) in
          check "a domain beyond the size raises its startup fault exactly"
            (match B.with_startup hook (fun () -> P.take pool) with
             | _ -> false | exception error -> error == fault);
          usage "a failed start beyond the size counts nothing" pool (usage_of 1 0 0 1);
          open_gate held;
          P.await busy;
          P.await (run_on pool ignore);
          usage "the pool serves work afterwards" pool (usage_of 1 1 0 1);
          P.release pool) faults)
        [B.Before_heap; Before_seed; Before_commit];
      let pool = P.create ~size:1 in
      with_domains_exhausted (fun () ->
          fails_reporting "a domain the runtime refuses is raised as its failure" "failed to allocate domain"
            (fun () -> P.take pool));
      usage "a refused start counts nothing" pool (usage_of 0 0 0 0);
      P.await (run_on pool ignore);
      P.release pool;
      let warm = P.create ~size:1 in
      P.await (run_on warm ignore);
      with_domains_exhausted (fun () ->
          let ran = ref false in
          P.await (run_on warm (fun () -> ran := true));
          check "an idle member serves work while the runtime refuses new domains" !ran);
      P.release warm);

  run "release ends idle members and retires working ones without waiting for them" (fun () ->
      let pool = P.create ~size:2 in
      let held = gate () in
      P.await (run_on pool ignore);
      let busy = run_on pool (fun () -> pass held) in
      P.await (run_on pool ignore);
      usage "one idle and one working member" pool (usage_of 2 1 0 2);
      P.release pool;
      usage "the idle member has ended, the working one retired" pool (usage_of 0 0 1 2);
      open_gate held;
      P.await busy;
      P.release pool;
      usage "every domain has ended and been joined" pool (usage_of 0 0 0 2);
      P.await (run_on pool ignore);
      usage "later work starts a new member" pool (usage_of 1 1 0 3);
      P.release pool);
  finish ()
