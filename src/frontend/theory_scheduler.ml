(** Workers never call client callbacks or retain ownership after a load. *)

[@@@warning "+4"]

(* Theory checks are bound by the processor, so a load uses every core
   unless told otherwise; loads running at once share them through the
   pool below. *)
let default_jobs () = Domain_budget.cores

(* The results probed before the coordinator publishes those found. It
   bounds what a run of warm results holds unpublished, and is a few
   theories because probing one is a lookup, not work worth batching. *)
let probe_batch = 16

(* Ranked tasks, of a priority and canonical index: highest priority first,
   and then the earliest index. *)
module Ranked = Stdlib.Set.Make (struct
    type t = int * int
    let compare (p, i) (q, j) = match Int.compare q p with 0 -> Int.compare i j | c -> c
  end)

(* [Published] holds no result: a whole library published in one load must
   not keep every theory's result alive until the load ends. *)
type 'a state = Waiting | Running | Skipped | Finished of ('a, exn * Printexc.raw_backtrace) result | Published

(* Worker domains are shared by every load and never terminate.  The
   kernel's domain-local caches are weak tables, that is ephemerons, and the
   OCaml 5.4 runtime can corrupt the ephemeron lists a terminating domain
   hands to the survivors, so that a later collection loops or crashes
   (ocaml/ocaml#14349, fixed in 5.5).  A worker kept for the next load never
   hands them over.  What a worker keeps between loads is its bounded caches,
   keyed by identity, never a result.

   At most [limit] workers run tasks at once, however many loads share the
   pool: checking is bound by the processor, and a domain beyond the cores
   adds no throughput, while every domain takes part in each stop-the-world
   minor collection.  A worker whose task waits for another load's check,
   rather than checking, is not counted meanwhile ({!blocking}), so that a
   waiting task never leaves a core idle; another worker may be spawned in
   its place, up to [Domain_budget.theory_workers] in all.  Work beyond the
   running workers waits in the queue.  While memory is pressured, live
   data near a budget or near exhausting the host, or a footprint at its
   backstop, no new task starts beside a running one; a footprint below the
   backstop never holds work back.  A footprint at its backstop that
   retains the free space of a passed peak drains the pool and compacts
   ({!Admission_policy}, {!Pool.decide_locked}).

   The queue puts the work some operation awaits, as a research request
   awaits its load, before speculative work nobody awaits yet.  Within each
   class the loads with work queued take turns: a load joins the back of
   the rotation when its first task is queued, and a worker takes the most
   urgent task of the load at the front, which then goes to the back if it
   has more queued.  A task's priority orders its own load's work and
   nothing else.  A load ranks its checks by the longest chain of its
   theories they lie beneath, a chain to its own roots; compared across
   loads, such chains would let a whole-library load, whose chains run the
   depth of the library, hold every core while a small load's root waits
   behind its entire backlog.  Taking turns, a load's next task waits for
   at most one turn of each other load of its class.  Work is promoted,
   keeping its load's turn and its order, once an operation starts
   awaiting its load ({!await}).

   Turns bound how long a load waits for its next task, not how long each
   of its tasks waits: a load with a backlog queued gets one task a round,
   so its last waited as many rounds as it had tasks, while each load that
   arrived meanwhile was served within one.  Under memory pressure, one
   task at a time, a backlog's tail waited behind every newcomer for
   longer than a request's limit.  So a check also ages: each time a task
   queued after it in its class is taken first, it is overtaken once, and
   a check overtaken as many times as the pool now admits tasks at once
   is due.  The oldest due check of the first class with checks queued is
   taken before any turn ({!Pool.front}).  A task overtakes a check only
   when no check of that class queued before it is due, so that the check
   had been overtaken fewer times than the pool admits: no check is ever
   overtaken by more tasks
   queued after it than the pool's [limit], and none more than once while
   memory pressure admits one task.  The wait of every queued check is
   thus bounded by the work queued before it and that many tasks after.

   Awaited work keeps its precedence over speculative work, which no aging
   overrides: speculative work delays nobody by waiting, and any operation
   that comes to wait for it promotes it ({!await}), with the arrival and
   the overtakings it had, so that among the awaited its bound holds from
   when it was queued.  Helpers age neither: their caller does all their
   work itself, never waits for one to start, and withdraws those still
   queued when it returns, so a helper's wait delays nothing.

   While memory pressure restrains admission to one task, helpers go last
   rather than first: the one task admitted is that of the front load among
   those with checks queued, and a helper only when no check is queued, so
   that the slot never sits empty.  A helper only adds to a caller that works throughout,
   and every load's discovery queues helpers, so ahead of every check they
   would hold the single slot for as long as new loads start, and a queued
   check would wait for all of them.

   A worker that finishes a task takes the next queued one at once.  Only a
   worker that finds no work for a short while waits at the idle boundary
   ({!Domain_budget.idle}), which shrinks its nursery: resizing a nursery
   is a minor collection of every domain, too dear to pay between two tasks
   when a coordinator is about to dispatch the next. *)
module Handoff = struct
  type handoff = Before_enqueue | Before_restore | Before_take | Before_run | Before_complete | After_lease | Before_finish
  let hook = Domain.DLS.new_key (fun () -> fun (_ : handoff) -> ())
  let with_handoff callback action =
    let previous = Domain.DLS.get hook in
    let restore () = Domain.DLS.set hook previous in
    Control_exception.cleanup_first ~finally:restore (fun () -> Domain.DLS.set hook callback; action ())
end

(* Whether an operation awaits the loads of a demand. A demand is awaited
   from the start or once {!await}ed, and is never speculative again. *)
type demand = bool Atomic.t

let speculative () = Atomic.make false
let awaited () = Atomic.make true
let is_awaited = Atomic.get

(* The demand of the loads the calling domain starts: a domain that names
   none starts speculative loads. *)
let loads_demand = Domain.DLS.new_key speculative

let current () = Domain.DLS.get loads_demand

let within demand action =
  let previous = Domain.DLS.get loads_demand in
  let restore () = Domain.DLS.set loads_demand previous in
  Control_exception.cleanup_first ~finally:restore (fun () -> Domain.DLS.set loads_demand demand; action ())

(* How long a worker that finds no task keeps looking before it waits at the
   idle boundary, and how often it looks meanwhile.  A coordinator dispatches
   the next ready task well within the grace of a completion it is woken
   for; a worker idle for longer than that is idle in earnest. *)
let linger_seconds = 0.002
let linger_poll_seconds = 0.0001

(* How often a worker that memory pressure alone holds back from queued work
   looks whether the pressure has receded.  No event announces that: a
   collection finds live data lower without a task ending.  Each look first
   relieves the pressure as {!Runtime_memory.reclaim} may, which confirms by
   a rate-limited full collection an estimate that counts garbage, and is a
   look of a drain ({!Admission_policy.decide}). *)
let admission_poll_seconds = 0.25

module Pool = struct
  (* A load's queued task: higher priority first, then earlier arrival. When
     it was queued orders nothing; it says how long it has waited. Arrivals
     are unique across every load, so that they order all queued work. *)
  type key = {priority : int; arrival : int; queued_at : float}

  module Order = Map.Make (struct
      type t = key
      let compare a b = match Int.compare b.priority a.priority with 0 -> Int.compare a.arrival b.arrival | c -> c
    end)

  (* A load's place in the rotation: awaited first, the helpers of an
     {!assist} ahead of every check of their class, then in turn. Turns are
     unique, so that a place names one load. *)
  type place = {speculative : bool; helping : bool; turn : int}

  module Rotation = Map.Make (struct
      type t = place
      let compare a b =
        match Bool.compare a.speculative b.speculative with
        | 0 -> (match Bool.compare b.helping a.helping with 0 -> Int.compare a.turn b.turn | c -> c)
        | c -> c
    end)

  let lock = Mutex.create ()
  let ready = Condition.create ()
  type task = {
    run : unit -> unit;
    start : unit -> bool;
    finish : unit -> unit;
    fail : exn -> unit;
    abort : exn -> unit;
    block : bool -> unit;
    hook : Handoff.handoff -> unit;
    mutable leased : bool;
  }

  (* A queued task, and how many tasks queued after it in its class have
     been taken before it. *)
  type entry = {task : task; mutable overtaken : int}

  (* The work one load, or one {!assist}, has queued, and while it has any,
     its place in the rotation, which a promotion or a turn changes. Its
     submitter withdraws a task by its key, which nothing changes. *)
  type lane = {demand : demand; helping : bool; mutable queue : entry Order.t; mutable place : place}

  let lane ~helping demand = {demand; helping; queue = Order.empty; place = {speculative = true; helping; turn = 0}}

  (* The lanes with work queued, by place; the last arrival and turn given;
     and the tasks queued in every lane. *)
  let rotation : lane Rotation.t ref = ref Rotation.empty
  let arrivals = ref 0
  let turns = ref 0
  let count = ref 0
  let queued () = !count
  let limit = min Domain_budget.cores Domain_budget.theory_workers

  (* The oldest check of the first class with checks queued that tasks
     queued after it have overtaken [due] times, if any. *)
  let overdue ~due =
    match Seq.find (fun (_, lane) -> not lane.helping) (Rotation.to_seq !rotation) with
    | None -> None
    | Some (first, _) ->
        Rotation.fold (fun place lane oldest ->
            if lane.helping || place.speculative <> first.speculative then oldest
            else Order.fold (fun key entry oldest ->
                if entry.overtaken < due then oldest
                else match oldest with
                  | Some (_, (earliest : key), _) when earliest.arrival < key.arrival -> oldest
                  | Some _ | None -> Some (lane, key, entry)) lane.queue oldest) !rotation None

  (* The task a worker takes next, while the pool admits [admitting] tasks
     at once: the oldest check due ({!overdue}), or else the most urgent of
     the load at the front, or, while admission is restrained, of the front
     load other than the helpers, if one has work queued. *)
  let front ~admitting =
    match overdue ~due:admitting with
    | Some _ as due -> due
    | None ->
        let chosen =
          if admitting >= limit then Rotation.min_binding_opt !rotation
          else match Seq.find (fun (_, lane) -> not lane.helping) (Rotation.to_seq !rotation) with
            | Some _ as check -> check
            | None -> Rotation.min_binding_opt !rotation in
        match chosen with
        | None -> None
        | Some (_, lane) -> let key, entry = Order.min_binding lane.queue in Some (lane, key, entry)

  (* [taken], of [lane], has started: every task queued before it in its
     class is overtaken once. The caller holds the lock. *)
  let overtake lane (taken : key) =
    Rotation.iter (fun place other ->
        if place.speculative = lane.place.speculative then
          Order.iter (fun key entry -> if key.arrival < taken.arrival then entry.overtaken <- entry.overtaken + 1)
            other.queue) !rotation

  (* The rotation once [lane] has [queue] and [place]: a lane with work
     joins or keeps the place, one without leaves. Computing it changes
     nothing; {!commit} does, without allocating. *)
  let rotated lane queue place =
    let rest = if Order.is_empty lane.queue then !rotation else Rotation.remove lane.place !rotation in
    if Order.is_empty queue then rest else Rotation.add place lane rest

  let commit lane queue place next =
    lane.queue <- queue; lane.place <- place; rotation := next

  (* Remove a task if it is still queued. The caller holds the lock. *)
  let remove_locked lane key =
    Order.mem key lane.queue && (
      let queue = Order.remove key lane.queue in
      commit lane queue lane.place (rotated lane queue lane.place);
      decr count;
      true)

  (* Workers free to take a task, whether still looking or waiting at the
     idle boundary; those waiting there; workers spawned but not yet free;
     workers running a task and not blocked; those whose task is in a
     blocking wait; those whose wait has ended, waiting for a core; and
     every worker spawned. *)
  let idle = ref 0
  let resting = ref 0
  let starting = ref 0
  let running = ref 0
  let blocked = ref 0
  let resuming = ref 0
  let spawned = ref 0

  (* The pool's admission phase, changed under the lock. *)
  let phase = ref Admission_policy.Open

  (* The most workers that may run tasks once another is taken: [limit],
     or one while memory is pressured ({!Runtime_memory.pressured}), or none
     while the pool drains to compact a retained footprint
     ({!Admission_policy}). A task holds what it checks until it finishes,
     so under that pressure no new task starts beside one running. A
     footprint below its backstop is no such pressure: beyond live data it
     is free space kept mapped until a compaction, which running less frees
     none of. One at its backstop that retains a passed peak would hold one
     task at a time for good, since with one always running no domain is
     idle for a compaction: the pool drains instead, then compacts. A task
     resuming after a blocking wait is under way already and resumes within
     [limit]. The caller holds the lock; with [~poll:false] the decision
     only enters or leaves a drain. *)
  let decide_locked ~poll =
    let readings = {Admission_policy.restrained = Runtime_memory.pressured (); retaining = Runtime_memory.retaining ();
                    rested = Runtime_memory.drain_rested (); requested = Runtime_memory.drain_requested ();
                    compactions = Runtime_memory.compactions (); running = !running; resuming = !resuming;
                    queued = !count; computing = Runtime_memory.computing_domains (); limit} in
    let decision = Admission_policy.decide !phase readings ~poll in
    phase := decision.phase;
    decision

  let admitting_locked () = (decide_locked ~poll:false).admitting

  let draining_locked () = match !phase with Admission_policy.Draining _ -> true | Open -> false

  (* Whether the calling domain is a worker running a task, and that task. *)
  let worker = Domain.DLS.new_key (fun () -> ref false)
  let serving : task option ref Domain.DLS.key = Domain.DLS.new_key (fun () -> ref None)

  (* The task to take now, if one may start. The caller holds the lock. *)
  let next_locked () =
    let admitting = admitting_locked () in
    if !running >= admitting || !resuming > 0 then None else front ~admitting

  (* Whether queued work waits only because memory pressure admits fewer
     tasks than run, which nothing announces the end of. The caller holds
     the lock. *)
  let held_back () = !count > 0 && !resuming = 0 && !running < limit

  (* A look of a worker held back: release the lock for a pause, so that it
     looks again, never collecting under the lock. A drain given up begins
     its rest under the lock, before another decision could begin the drain
     again; a drain's compaction runs outside it, and wakes every worker
     held back once it has run. *)
  let pause_locked () =
    let decision = decide_locked ~poll:true in
    if decision.action = Admission_policy.Give_up then Runtime_memory.abandon_drain ();
    Mutex.unlock lock;
    let look () =
      Runtime_memory.relieve ();
      match decision.action with
      | Admission_policy.Compact when Runtime_memory.compact_drained () -> true
      | Compact | Give_up | Wait -> Runtime_memory.reclaim (); Unix.sleepf admission_poll_seconds; false in
    match look () with
    | compacted -> Mutex.lock lock; if compacted then Condition.broadcast ready
    | exception error -> Mutex.lock lock; raise error

  let report_callback_failure error =
    if not (Control_exception.is_control error) then (
      try Stderr_line.print ("graded: a theory task callback failed: " ^ Printexc.to_string error) with _ -> ())

  let cycle started =
    (* Allocate ownership state, callbacks and DLS slots before taking work.
       Waiting only peeks: nursery restoration can never lose a queued task. *)
    let owned = ref false and waiting = ref false in
    let counted = Domain.DLS.get worker and current = Domain.DLS.get serving in
    (* The worker's own demand, which no operation awaits, and that of the
       task taken: the work a task starts here, as a nested load or the
       helpers it asks for ({!assist}), has the demand of the task's load. *)
    let own = Domain.DLS.get loads_demand in
    let taken = ref own in
    let depart_locked () =
      if !waiting then (waiting := false; decr idle);
      if !owned then (owned := false; if !counted then decr running; counted := false; current := None);
      Condition.broadcast ready in
    let depart () = if !owned || !waiting then Mutex.protect lock depart_locked in
    let free_locked () =
      if !started then (started := false; decr starting);
      if not !waiting then (waiting := true; incr idle) in
    let wait_locked () =
      free_locked ();
      incr resting;
      (match while !count = 0 || !running >= admitting_locked () || !resuming > 0 do
           if held_back () then pause_locked () else Condition.wait ready lock done with
       | () -> decr resting
       | exception error -> decr resting; raise error);
      Option.iter (fun (_, _, entry) -> entry.task.hook Handoff.Before_restore) (next_locked ()) in
    let wait () = Domain_budget.idle (fun () -> Mutex.protect lock wait_locked) in
    let take_locked () =
      match next_locked () with
      | None -> free_locked (); None
      | Some (lane, key, {task; _}) ->
      (* The load whose task is taken goes to the back of the rotation. *)
      let queue = Order.remove key lane.queue and turn = !turns + 1 and result = Some task in
      let place = {lane.place with turn} in
      let next = rotated lane queue place in
      let dequeue () = commit lane queue place next; turns := turn; decr count in
      task.hook Handoff.Before_take;
      (* The load lease precedes queue removal. Its close can no longer
         return and close the wake pipe while setup owns this task. *)
      let leased = match task.start () with
        | value -> value
        | exception error -> dequeue (); task.abort error; raise error in
      task.leased <- leased;
      dequeue ();
      overtake lane key;
      if !started then (started := false; decr starting);
      if !waiting then (waiting := false; decr idle);
      incr running;
      counted := true;
      current := result;
      taken := lane.demand;
      owned := true;
      result in
    (* Queued work is taken at once, without an idle boundary. A worker that
       finds none looks again for a short while, counted free so that no
       worker is spawned in its place, and only then waits at the boundary. *)
    let rec rest () =
      wait ();
      match Mutex.protect lock take_locked with Some task -> task | None -> rest () in
    let rec linger deadline =
      match Mutex.protect lock take_locked with
      | Some task -> task
      | None when Unix.gettimeofday () < deadline -> Unix.sleepf linger_poll_seconds; linger deadline
      | None -> rest () in
    let take () =
      match Mutex.protect lock take_locked with
      | Some task -> task
      | None -> linger (Unix.gettimeofday () +. linger_seconds) in
    let finish task =
      (* Work and result delivery have ended. Release the global slot before
         waking a load whose final lease may let its coordinator return. *)
      depart ();
      match task.finish () with
      | () -> ()
      | exception error -> report_callback_failure error; task.abort error in
    let run () =
      let task = take () in
      Domain.DLS.set loads_demand !taken;
      match (if task.leased then (
          task.hook Handoff.Before_run;
          Runtime_memory.working task.run)) with
      | () -> finish task
      | exception error ->
          (match task.fail error with
           | () -> finish task
           | exception failure -> task.abort failure; finish task) in
    let leave () = Domain.DLS.set loads_demand own; taken := own; depart () in
    Control_exception.cleanup_first ~finally:leave run

  let rec serve started =
    (* Recovery before a task is taken retries only queue/setup work. Never
       repeat a task body; its failure is delivered through the owned lease.
       A setup callback may raise anything, and a worker is permanent: one
       that let the error escape would end its domain with the pool still
       counting it. So every error but an interrupt is survived, and one
       that is not a control exception is reported rather than lost. *)
    (try cycle started with
     | Sys.Break -> raise Sys.Break
     | error -> report_callback_failure error; Unix.sleepf 0.001);
    serve started

  (* Spawn a worker for queued work that no worker waiting, starting or able
     to run will take. The caller holds the lock. *)
  let wanted () =
    queued () > !idle + !starting && !running + !starting + !resuming < limit && !spawned < Domain_budget.theory_workers

  let rollback_spawn () =
    decr starting; decr spawned;
    let stranded = if !idle + !starting + !running = 0 then (
        let lanes = !rotation in
        let stranded = Rotation.fold (fun _ lane stranded ->
            Order.fold (fun _ entry stranded -> entry.task :: stranded) lane.queue stranded) lanes [] in
        Rotation.iter (fun _ lane -> lane.queue <- Order.empty) lanes;
        rotation := Rotation.empty; count := 0;
        List.rev stranded)
      else [] in
    Condition.broadcast ready;
    stranded

  let unavailable = Control_exception.limit "the shared theory pool has no available worker after startup failed"

  type starter = {
    started : bool ref;
    failure : exn ref;
    stranded : bool ref;
    fail_stranded : task -> unit;
  }

  let prepare_start ?owner () =
    let failure = ref Out_of_memory in
    let fail_stranded task =
      match (if task.start () then (
          let error = match owner with Some owned when owned == task -> !failure | _ -> unavailable in
          task.fail error;
          task.finish ())) with
      | () -> ()
      | exception error ->
          (* One failing callback cannot strand later detached tasks. Abort
             bypasses hooks and settles through preallocated lease/reply state. *)
          report_callback_failure error;
          (try task.abort error with failure -> report_callback_failure failure) in
    {started = ref true; failure; stranded = ref false; fail_stranded}

  let spawn_worker starter =
    (* Never let a permanent worker capture the starter's queued origin task. *)
    let started = starter.started in
    match Domain_budget.spawn (fun () -> serve started) with
    | (_ : unit Domain.t) -> None
    | exception error ->
        starter.failure := error;
        let stranded = Mutex.protect lock rollback_spawn in
        starter.stranded := stranded <> [];
        List.iter starter.fail_stranded stranded;
        Some error

  (* Queue [task] in [lane], spawning a worker unless one is free to take it
     or the pool is full.  A worker that cannot be spawned leaves the task
     to the others, or, where there are none, withdraws it and raises. *)
  let submit ~lane ~priority ~register task =
    let ticket, starter = Mutex.protect lock (fun () ->
        if queued () >= Domain_budget.theory_workers * (Domain_budget.operations + 2) then
          Search_control.exceeded "the shared theory queue reached its bounded capacity";
        let ticket = {priority; arrival = !arrivals + 1; queued_at = Unix.gettimeofday ()} in
        let queue = Order.add ticket {task; overtaken = 0} lane.queue in
        (* A lane without work joins the back of the rotation, its class read
           under the lock, which a promotion takes after its demand is
           awaited: the work is queued awaited, or promoted. *)
        let joining = Order.is_empty lane.queue in
        let turn = if joining then !turns + 1 else !turns in
        let place = if joining then {speculative = not (Atomic.get lane.demand); helping = lane.helping; turn}
          else lane.place in
        let next = rotated lane queue place in
        let spawn = !count + 1 > !idle + !starting
                    && !running + !starting + !resuming < limit && !spawned < Domain_budget.theory_workers in
        let starter = if spawn then Some (prepare_start ~owner:task ()) else None in
        let result = ticket, starter in
        (* Register the caller's ticket before the task can run. A failed
           registration or allocation leaves the shared queue unchanged. *)
        register ticket;
        task.hook Handoff.Before_enqueue;
        commit lane queue place next;
        arrivals := ticket.arrival; turns := turn; incr count;
        if spawn then (incr starting; incr spawned);
        Condition.broadcast ready;
        result) in
    (match starter with None -> () | Some starter ->
      match spawn_worker starter with
      | None -> ()
      | Some error ->
          if !(starter.stranded) || error = Sys.Break || error = Search_control.Cancelled then raise error;
          let withdrawn = Mutex.protect lock (fun () ->
              !idle + !starting + !running = 0 && remove_locked lane ticket) in
          if withdrawn then raise error);
    ticket

  let withdraw lane tickets = Mutex.protect lock (fun () ->
      List.iter (fun ticket -> ignore (remove_locked lane ticket)) tickets;
      Condition.broadcast ready)

  (* Move the lanes of [demand] with speculative work ahead of all
     speculative work, among the awaited, keeping their turns. *)
  let promote demand = Mutex.protect lock (fun () ->
      let promoted = Rotation.filter (fun place lane -> place.speculative && lane.demand == demand) !rotation in
      if not (Rotation.is_empty promoted) then (
        rotation := Rotation.fold (fun place lane lanes ->
            let awaited = {place with speculative = false} in
            lane.place <- awaited;
            Rotation.add awaited lane (Rotation.remove place lanes)) promoted !rotation;
        Condition.broadcast ready))

  let blocking wait =
    let counted = Domain.DLS.get worker in
    if not !counted then Runtime_memory.parked wait
    else (
      let resume_locked () =
        decr blocked;
        incr resuming;
        (match (while !running >= limit do Condition.wait ready lock done) with
         | () -> decr resuming; incr running; counted := true; Condition.broadcast ready
         | exception error -> decr resuming; Condition.broadcast ready; raise error) in
      let resume () = Mutex.protect lock resume_locked in
      (* The task's load counts it against its jobs again before it competes
         for a core, so that the load never dispatches past its jobs on the
         strength of a wait that has ended. *)
      let task = !(Domain.DLS.get serving) in
      let released = ref false and announced = ref false in
      let withdraw () =
        if !announced then (announced := false; Option.iter (fun (task : task) -> task.block false) task) in
      let restore () = if !released then Control_exception.cleanup_first ~finally:resume withdraw else withdraw () in
      let run () =
        let spawn = Mutex.protect lock (fun () ->
            counted := false;
            decr running;
            incr blocked;
            released := true;
            Condition.broadcast ready;
            let spawn = wanted () in
            let starter = if spawn then Some (prepare_start ()) else None in
            if spawn then (incr starting; incr spawned);
            starter) in
        Option.iter (fun (task : task) -> task.block true; announced := true) task;
        Option.iter (fun starter -> ignore (spawn_worker starter)) spawn;
        Runtime_memory.parked wait in
      Control_exception.cleanup_first ~finally:restore run)

  let usage () = Mutex.protect lock (fun () ->
      let awaited = Seq.fold_left (fun awaited (_, lane) -> awaited + Order.cardinal lane.queue) 0
          (Seq.take_while (fun (place, _) -> not place.speculative) (Rotation.to_seq !rotation)) in
      let earliest = Rotation.fold (fun _ lane earliest ->
          Order.fold (fun key _ earliest -> Float.min key.queued_at earliest) lane.queue earliest) !rotation Float.infinity in
      let waited = if Float.is_finite earliest then Float.max 0. (Unix.gettimeofday () -. earliest) else 0. in
      !running, !blocked, !resuming, queued (), awaited, !spawned, waited, admitting_locked (), draining_locked ())
  let resting () = Mutex.protect lock (fun () -> !resting)
end

let blocking = Pool.blocking

let await demand = if not (Atomic.exchange demand true) then Pool.promote demand

(* The caller works throughout, so that assistance only ever adds to it: a
   pool busy with other loads' checks delays nothing. Helpers are queued
   ahead of every check of their class, since the caller's load waits on
   them before it dispatches any; those still queued when the caller's work
   returns are withdrawn, and those running are awaited. A helper's lease
   and settlement follow {!run_with_steps}'s; [assisting] counts the
   helpers holding a lease, across every caller. *)
let assisting = Atomic.make 0

let assist ~jobs ~control work =
  if jobs < 1 then invalid_arg "theory scheduler: assistance jobs must be positive";
  let helpers = min (jobs - 1) (Pool.limit - 1) in
  if helpers <= 0 then work control
  else (
    let lane = Pool.lane ~helping:true (current ()) in
    let lock = Mutex.create () and settled = Condition.create () in
    let stopped = Atomic.make false and in_flight = ref 0 and queued = ref [] and failure = Atomic.make None in
    let local = Search_control.worker control ~cancelled:(fun () -> Atomic.get stopped) ~trace:None in
    let submit () =
      let leased = ref false in
      let settle () = Mutex.protect lock (fun () ->
          if !leased then (leased := false; decr in_flight; Atomic.decr assisting; Condition.broadcast settled)) in
      let start () = Mutex.protect lock (fun () ->
          if !leased then true
          else if Atomic.get stopped then false
          else (incr in_flight; Atomic.incr assisting; leased := true; true)) in
      (* A helper stopped by the caller's return or cancellation has nothing
         to report; any other failure is the caller's. *)
      let fail error =
        if not (Control_exception.is_control error) then
          ignore (Atomic.compare_and_set failure None (Some (error, Printexc.get_raw_backtrace ()))) in
      let task = {Pool.run = (fun () -> work local); start; finish = settle; fail; abort = (fun _ -> settle ());
                  block = ignore; hook = ignore; leased = false} in
      (* Helpers are interchangeable: one priority, taken in arrival. *)
      ignore (Pool.submit ~lane ~priority:0 ~register:(fun ticket -> queued := ticket :: !queued) task) in
    let close () =
      Atomic.set stopped true;
      Fun.protect ~finally:(fun () -> Mutex.protect lock (fun () -> while !in_flight > 0 do Condition.wait settled lock done))
        (fun () -> Pool.withdraw lane !queued) in
    Control_exception.cleanup_first ~finally:close (fun () ->
        (* A helper the pool cannot take leaves its work to the others. *)
        (try for _ = 1 to helpers do submit () done with
         | Search_control.Resource_limit _ -> ()
         | error when not (Control_exception.is_control error) -> ());
        work control);
    match Atomic.get failure with
    | Some (error, backtrace) -> Printexc.raise_with_backtrace error backtrace
    | None -> ())

(* A load's places, shared by the theories it checks and the helpers its
   theories borrow places for. [occupied] counts the load's tasks running
   and not in a {!blocking} wait, [lent] the places helpers hold, and
   [waiting] whether a theory of the load is ready to run with no place:
   while one is, no place is lent, and helpers give theirs back. *)
type places = {
  limit : int;
  places_lock : Mutex.t;
  mutable occupied : int;
  mutable lent : int;
  mutable waiting : bool;
  mutable wake : unit -> unit;  (* Tells the load a place has been given back. *)
}

let places ~jobs =
  if jobs < 1 then invalid_arg "theory checking jobs must be positive";
  {limit = min jobs Domain_budget.theory_workers; places_lock = Mutex.create (); occupied = 0; lent = 0; waiting = false;
   wake = ignore}

let capacity places = places.limit

let with_places places action = Mutex.protect places.places_lock (fun () -> action places)

let idle places = with_places places (fun places ->
    if places.waiting then 0 else max 0 (places.limit - places.occupied - places.lent))

let borrow places = with_places places (fun places ->
    if not places.waiting && places.occupied + places.lent < places.limit then (places.lent <- places.lent + 1; true)
    else false)

let give_back places =
  with_places places (fun places -> places.lent <- places.lent - 1);
  places.wake ()

let wanted places = with_places places (fun places -> not places.waiting)

let lend places ~control ~helper action =
  let lane = Pool.lane ~helping:true (current ()) in
  let lock = Mutex.create () and settled = Condition.create () in
  let stopped = Atomic.make false and failure = Atomic.make None in
  let pending = ref 0 and in_flight = ref 0 and queued = ref [] in
  let local = Search_control.worker control ~cancelled:(fun () -> Atomic.get stopped) ~trace:None in
  let wanted () = wanted places in
  let submit () =
    let leased = ref false and counted = ref true in
    (* A helper leaves the count of those pending once it starts, or is
       withdrawn or refused before. *)
    let uncount () = if !counted then (counted := false; decr pending) in
    let settle () = Mutex.protect lock (fun () ->
        uncount ();
        if !leased then (leased := false; decr in_flight; Atomic.decr assisting; Condition.broadcast settled)) in
    let start () = Mutex.protect lock (fun () ->
        uncount ();
        if !leased then true
        else if Atomic.get stopped then false
        else (incr in_flight; Atomic.incr assisting; leased := true; true)) in
    let fail error =
      if not (Control_exception.is_control error) then
        ignore (Atomic.compare_and_set failure None (Some (error, Printexc.get_raw_backtrace ()))) in
    (* A helper that finds no idle place has nothing to do. *)
    let run () =
      if borrow places then
        Control_exception.cleanup_first ~finally:(fun () -> give_back places) (fun () -> helper ~wanted local) in
    let task = {Pool.run; start; finish = settle; fail; abort = (fun _ -> settle ()); block = ignore; hook = ignore;
                leased = false} in
    Mutex.protect lock (fun () -> incr pending);
    match Pool.submit ~lane ~priority:0 ~register:(fun ticket -> queued := ticket :: !queued) task with
    | _ -> ()
    | exception error -> Mutex.protect lock uncount; raise error in
  let recruit () =
    if not (Atomic.get stopped) then (
      let wanted = idle places - Mutex.protect lock (fun () -> !pending) in
      (* A helper the pool cannot take leaves its work to the others. *)
      try for _ = 1 to wanted do submit () done with
      | Search_control.Resource_limit _ -> ()
      | error when not (Control_exception.is_control error) -> ()) in
  let close () =
    Atomic.set stopped true;
    Fun.protect ~finally:(fun () -> Mutex.protect lock (fun () -> while !in_flight > 0 do Condition.wait settled lock done))
      (fun () -> Pool.withdraw lane !queued) in
  let outcome = Control_exception.cleanup_first ~finally:close (fun () -> action ~recruit) in
  match Atomic.get failure with
  | Some (error, backtrace) -> Printexc.raise_with_backtrace error backtrace
  | None -> outcome

module For_test = struct
  include Handoff
  let resting = Pool.resting
end

type usage = { running : int; assisting : int; blocked : int; resuming : int; queued : int; awaited : int; workers : int; limit : int; admitting : int;
               draining : bool; oldest_queued_seconds : float }

(* A helper is counted assisting from its start to its settlement, inside
   the pool's count of the workers running, which is read apart: the two
   are reconciled so that neither count is ever negative. *)
let usage () =
  let running, blocked, resuming, queued, awaited, workers, oldest_queued_seconds, admitting, draining = Pool.usage () in
  let assisting = min running (Atomic.get assisting) in
  {running = running - assisting; assisting; blocked; resuming; queued; awaited; workers; limit = Pool.limit; admitting;
   draining; oldest_queued_seconds}

let close_pipe reader writer =
  match Unix.close reader with
  | () -> Unix.close writer
  | exception error -> Unix.close writer; raise error

let with_pipe action =
  let reader, writer = Unix.pipe ~cloexec:true () in
  match action reader writer with
  | value -> close_pipe reader writer; value
  | exception error ->
      close_pipe reader writer;
      let backtrace = Printexc.get_raw_backtrace () in
      Printexc.raise_with_backtrace error backtrace

let run_with_steps ~(places : places) ~steps ~ready ~priority ~independent ~control ~dependencies ~prepare ~successful ~complete ~publish =
  let jobs = places.limit in
  let count = Array.length dependencies in
  Array.iteri (fun index deps ->
      if List.exists (fun dep -> dep < 0 || dep >= index) deps then
        invalid_arg "theory scheduler: dependencies must precede their dependants") dependencies;
  (* A quiet request stays quiet in its workers: formatting engine traces
     that nobody reads would dominate every long search. *)
  let budget index =
    Search_control.poll control;
    let max_steps = steps index in
    if max_steps < 1 then invalid_arg "theory search allowance must be positive";
    let local = Search_control.start {Search_control.default with max_steps} in
    if not (Search_control.tracing control) then Search_control.quiet local;
    local in
  let serial = jobs = 1 || count <= 1 in
  let trace = if Search_control.has_trace control then
      Some (if serial then Search_control.forward_trace control
            else fun (event : Search_control.event) -> Search_control.report control ~engine:event.engine event.message)
    else None in
  (* Serial work already records on this domain. Parallel worker events must
     cross into the coordinator's recorder when their queue is delivered. *)
  if serial then (
    let next = ref 0 and continuing = ref true in
    let succeeded = Array.make count false in
    while !next < count && !continuing do
      Search_control.poll control;
      if List.for_all (fun dep -> succeeded.(dep)) dependencies.(!next) then (
        let result = match ready !next with
          | Some result -> result
          | None ->
              let work = prepare !next in
              let local = Search_control.worker (budget !next) ~cancelled:(fun () -> Search_control.poll control; false) ~trace in
              let occupy count = with_places places (fun places -> places.occupied <- count) in
              occupy 1;
              Control_exception.cleanup_first ~finally:(fun () -> occupy 0) (fun () -> work local) in
        succeeded.(!next) <- successful result;
        continuing := succeeded.(!next) || independent;
        if succeeded.(!next) then complete !next result;
        publish !next result);
      incr next
    done;
    Search_control.poll control)
  else (
    with_pipe (fun wake_read wake_write ->
    Unix.set_nonblock wake_read; Unix.set_nonblock wake_write;
    (* Completion and trace notifications wake the coordinator immediately.
       A full pipe already guarantees a wakeup; writers must never block during
       cancellation. The timeout keeps caller-owned cancellation callbacks live. *)
    let notify () =
      try ignore (Unix.write_substring wake_write "x" 0 1) with
      | Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK | Unix.EINTR), _, _) -> () in
    let wake_bytes = Bytes.create 1024 in
    let drain () =
      let reading = ref true in
      while !reading do
        try if Unix.read wake_read wake_bytes 0 (Bytes.length wake_bytes) = 0 then reading := false with
        | Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK), _, _) -> reading := false
        | Unix.Unix_error (Unix.EINTR, _, _) -> ()
      done in
    let states = Array.make count Waiting in
    let replies = Array.init count (fun _ -> Atomic.make None) in
    let cutoff = Atomic.make count and stopped = Atomic.make false in
    let events = Queue.create () and finished_tasks = Queue.create () and in_flight = ref 0 in
    let missed_completion = Atomic.make false in
    let no_backtrace = Printexc.get_callstack 0 in
    let memory_failure = Some (Error (Out_of_memory, no_backtrace))
    and stack_failure = Some (Error (Stack_overflow, no_backtrace))
    and cancelled_failure = Some (Error (Search_control.Cancelled, no_backtrace)) in
    let hook = Domain.DLS.get For_test.hook in
    let lock = Mutex.create () and settled = Condition.create () in
    let cancelled index () = Atomic.get stopped || index > Atomic.get cutoff in
    let emit index event =
      let sent = ref false in
      while not !sent do
        if cancelled index () then raise Search_control.Cancelled;
        sent := Mutex.protect lock (fun () ->
            if Queue.length events >= 1024 then false
            else (Queue.push event events; true));
        if !sent then notify () else Unix.sleepf 0.001
      done in
    (* Dequeue acquires a load lease while checking [stopped]. Close marks
       stopped before withdrawal, then waits for every acquired lease, so no
       worker touches the load's state or pipe after [run] returns. *)
    let lane = Pool.lane ~helping:false (current ()) and queued = ref [] in
    (* This load's tasks in a {!blocking} wait. They count against neither
       the cores nor this load's jobs meanwhile. *)
    let block waiting =
      with_places places (fun places -> places.occupied <- places.occupied + if waiting then -1 else 1);
      if waiting then notify () in
    places.wake <- notify;
    let submit ~priority ~fail ~terminal run =
      let leased = ref false in
      let settle_locked () = if !leased then (
          leased := false; decr in_flight; Condition.broadcast settled) in
      let settle () = Mutex.protect lock settle_locked in
      let begin_locked () =
        if !leased then true
        else if Atomic.get stopped then false else (incr in_flight; leased := true; true) in
      let begin_ () = Mutex.protect lock begin_locked in
      let start () = let started = begin_ () in hook For_test.After_lease; started in
      let finish () = hook For_test.Before_finish; settle () in
      let abort error =
        if begin_ () then (
          match terminal error with
          | () -> settle ()
          | exception failure -> settle (); raise failure) in
      let register ticket = queued := ticket :: !queued in
      let task = {Pool.run; start; finish; fail; abort; block; hook; leased = false} in
      ignore (Pool.submit ~lane ~priority ~register task) in

    let await_settled () = while !in_flight > 0 do Condition.wait settled lock done in
    let wait_for_tasks () = Mutex.protect lock await_settled in
    let close () =
      Atomic.set stopped true;
      with_places places (fun places -> places.waiting <- false; places.wake <- ignore);
      (match Pool.withdraw lane !queued with
       | () -> queued := []; wait_for_tasks ()
       | exception error -> queued := []; wait_for_tasks (); raise error) in
    (* [published] marks the results published successfully, [announced]
       every result handed to [publish]. *)
    let next = ref 0 and published = Array.make count false and announced = Array.make count false in
    (* Results are published as they finish, in the order they finish,
       which follows their dependencies: a task is dispatched only once its
       dependencies have finished, and so after they were queued here.
       Waiting for canonical order instead would hold every result behind
       the earliest position still unfinished, which dispatch by priority
       may leave until last. Without [independent], a failure is published
       only in canonical order, once every earlier position has finished,
       so that the failure a load stops at is its first canonical one. *)
    let publishable = Queue.create () in
    let successors = Array.make count [] in
    Array.iteri (fun index imports -> List.iter (fun imported ->
        successors.(imported) <- index :: successors.(imported)) imports) dependencies;
    let remaining = Array.map List.length dependencies in
    (* Cold tasks wait for dispatch highest priority first, and then in
       canonical order. A task's priority is asked once, when it turns cold. *)
    let ranks = Array.make count 0 in
    let probing = ref Ranked.empty and cold = ref Ranked.empty in
    let ready_now index =
      ranks.(index) <- priority index;
      probing := Ranked.add (ranks.(index), index) !probing in
    Array.iteri (fun index remaining -> if remaining = 0 then ready_now index) remaining;
    let skip_descendants index =
      let pending = Queue.create () in
      List.iter (fun child -> Queue.push child pending) successors.(index);
      while not (Queue.is_empty pending) do
        let child = Queue.pop pending in
        if states.(child) = Waiting then (
          states.(child) <- Skipped;
          probing := Ranked.remove (ranks.(child), child) !probing;
          cold := Ranked.remove (ranks.(child), child) !cold;
          List.iter (fun child -> Queue.push child pending) successors.(child))
      done in
    (* Cancellation ends a load, not the work it finished: once every worker
       has stopped, each successful task not yet published whose
       dependencies were is published, in canonical order, so that a cached
       result survives the request that computed it. A callback that is
       itself cancelled ends this early. *)
    let salvage () =
      Array.iteri (fun index reply ->
          match states.(index), Atomic.get reply with
          | Running, Some outcome -> states.(index) <- Finished outcome
          | (Waiting | Running | Skipped | Finished _ | Published), None | (Waiting | Skipped | Finished _ | Published), Some _ -> ()) replies;
      try
        for index = !next to count - 1 do
          match states.(index) with
          | Finished (Ok result) when not announced.(index) && successful result
                                      && List.for_all (fun dep -> published.(dep)) dependencies.(index) ->
              announced.(index) <- true;
              publish index result;
              published.(index) <- true
          | Finished (Ok _ | Error _) | Waiting | Running | Skipped | Published -> ()
        done
      with error when Control_exception.is_control error -> () in
    (* A finished task's result, successful or not, decides which tasks may
       go on. *)
    let finished index outcome =
      states.(index) <- Finished outcome;
      (match outcome with
       | Ok result when independent || successful result -> Queue.push index publishable
       | Ok _ | Error _ -> ());
      match outcome with
      | Ok result when successful result ->
          complete index result;
          List.iter (fun child ->
              remaining.(child) <- remaining.(child) - 1;
              if remaining.(child) = 0 then ready_now child) successors.(index)
      | Ok _ when independent -> skip_descendants index
      | Ok _ | Error _ -> Atomic.set cutoff (min index (Atomic.get cutoff)) in
    match Control_exception.cleanup_first ~finally:close (fun () ->
        let active = ref 0 in
        let deliver () =
          let batch = Mutex.protect lock (fun () -> let batch = Queue.fold (fun acc event -> event :: acc) [] events in Queue.clear events; List.rev batch) in
          Option.iter (fun report -> List.iter report batch) trace in
        (* Each task this load has dispatched and not seen finish holds one
           of its places, unless it is in a blocking wait, so that a load
           whose tasks await other loads' checks still keeps its jobs busy.
           Those waiting are still bounded by the pool's workers, which keeps
           every load within its share of the shared queue. *)
        let free () = !active < Domain_budget.theory_workers
                      && with_places places (fun places -> places.occupied + places.lent < jobs) in
        let launch index =
          let work = prepare index in
          let local = Search_control.worker (budget index) ~cancelled:(cancelled index)
              ~trace:(Option.map (fun _ -> emit index) trace) in
          states.(index) <- Running;
          incr active;
          with_places places (fun places -> places.occupied <- places.occupied + 1);
          let outgoing = ref memory_failure in
          let enqueue () =
            hook For_test.Before_complete;
            if Atomic.compare_and_set replies.(index) None !outgoing then (
              Queue.push index finished_tasks; true)
            else false in
          let reply_with reply =
            outgoing := reply;
            match Mutex.protect lock enqueue with
            | true -> notify ()
            | false -> ()
            | exception (Out_of_memory | Stack_overflow) ->
                (* The completed result is valid even if queue-cell creation
                   failed. Publish without allocating and ask the caller to
                   inspect replies once, rather than leave a running task. *)
                ignore (Atomic.compare_and_set replies.(index) None reply);
                Atomic.set missed_completion true;
                notify () in
          let failure_reply error =
            let reply = match error with
              | Out_of_memory -> memory_failure
              | Stack_overflow -> stack_failure
              | Search_control.Cancelled -> cancelled_failure
              | _ ->
                  (try Some (Error (error, Printexc.get_raw_backtrace ())) with
                   | Out_of_memory -> memory_failure | Stack_overflow -> stack_failure) in
            reply in
          let fail error = reply_with (failure_reply error) in
          let terminal error =
            let reply = failure_reply error in
            ignore (Atomic.compare_and_set replies.(index) None reply);
            Atomic.set missed_completion true;
            notify () in
          submit ~priority:ranks.(index) ~fail ~terminal (fun () ->
              Search_control.poll local;
              let result = work local in
              reply_with (Some (Ok result))) in
        (* Take in the tasks that have finished, probe the results at hand
           they make ready, and dispatch cold work into the places freed.
           A cold task beyond the cutoff can never run and is dropped. *)
        let advance ~probe =
          let ended = Mutex.protect lock (fun () ->
              let ended = Queue.fold (fun ended index -> index :: ended) [] finished_tasks in
              Queue.clear finished_tasks;
              let ended = if Atomic.exchange missed_completion false then
                  Array.fold_left (fun (index, ended) reply ->
                      index + 1, if states.(index) = Running && Option.is_some (Atomic.get reply)
                      then index :: ended else ended) (0, []) replies |> snd
                else ended in
              List.sort_uniq Int.compare ended) in
          List.iter (fun index -> match states.(index), Atomic.get replies.(index) with
              | Running, Some outcome ->
                  decr active;
                  with_places places (fun places -> places.occupied <- places.occupied - 1);
                  finished index outcome
              | (Waiting | Running | Skipped | Finished _ | Published), None | (Waiting | Skipped | Finished _ | Published), Some _ -> ()) ended;
          (* Probe each dependency-ready result once, even while this load's
             cold tasks occupy its places. Warm chains need no pool work.
             Probing goes by priority and stops after a batch, so that the
             results it finds are published, and a publication may release
             them, before it finds more: a library of warm theories would
             otherwise be held whole until the last was probed. A
             publication only dispatches into the places it frees. *)
          let probed = ref 0 in
          while probe && !probed < probe_batch && not (Ranked.is_empty !probing) do
            let (_, index) as entry = Ranked.min_elt !probing in
            probing := Ranked.remove entry !probing;
            if index <= Atomic.get cutoff then begin
              incr probed;
              match ready index with
              | Some result -> finished index (Ok result)
              | None -> cold := Ranked.add entry !cold
            end
          done;
          while free () && not (Ranked.is_empty !cold) do
            let (_, index) as entry = Ranked.min_elt !cold in
            cold := Ranked.remove entry !cold;
            if index <= Atomic.get cutoff then launch index
          done;
          (* A theory ready with no place takes back the places lent. *)
          let waiting = not (Ranked.is_empty !cold) in
          with_places places (fun places -> places.waiting <- waiting) in
        let announce index result =
          deliver (); Search_control.poll control;
          announced.(index) <- true;
          publish index result;
          if successful result then (
            published.(index) <- true;
            states.(index) <- Published;
            Atomic.set replies.(index) None);
          advance ~probe:false in
        (* Each finished result due for publication, in the order it finished. *)
        let rec publish_finished () =
          match Queue.take_opt publishable with
          | None -> ()
          | Some index ->
              (match states.(index) with
               | Finished (Ok result) when not announced.(index) && index <= Atomic.get cutoff -> announce index result
               | Finished (Ok _ | Error _) | Waiting | Running | Skipped | Published -> ());
              publish_finished () in
        while !next < count && !next <= Atomic.get cutoff do
          drain ();
          Search_control.poll control;
          deliver ();
          Search_control.poll control;
          advance ~probe:true;
          (* Publication runs on the coordinator after dispatch, so that a
             slow publication never leaves this load's places empty; the
             work finishing meanwhile is dispatched for between results. *)
          publish_finished ();
          let advancing = ref true in
          while !next < count && !next <= Atomic.get cutoff && !advancing do
            match states.(!next) with
            | Finished (Ok result) ->
                let index = !next in
                incr next;
                if not announced.(index) then announce index result;
                publish_finished ()
            | Finished (Error (error, backtrace)) -> Printexc.raise_with_backtrace error backtrace
            | Skipped | Published -> incr next
            | Waiting | Running -> advancing := false
          done;
          if !active > 0 && Ranked.is_empty !probing && !next < count && !next <= Atomic.get cutoff then
            (* The wait for this load's tasks is parked: a drained pool's
               compaction waits for no coordinator. *)
            (try ignore (Runtime_memory.parked (fun () -> Unix.select [wake_read] [] [] 0.01))
             with Unix.Unix_error (Unix.EINTR, _, _) -> ())
        done;
        deliver ();
        Search_control.poll control) with
    | () -> ()
    | exception error when Control_exception.is_control error ->
        let backtrace = Printexc.get_raw_backtrace () in
        salvage ();
        Printexc.raise_with_backtrace error backtrace))

let run ~ready ~priority ~independent ~jobs ~control ~dependencies ~prepare ~successful ~complete ~publish =
  if jobs < 1 then invalid_arg "theory checking jobs must be positive";
  run_with_steps ~places:(places ~jobs) ~steps:(fun _ -> Search_control.default.max_steps) ~ready ~priority ~independent
    ~control ~dependencies ~prepare ~successful ~complete ~publish
