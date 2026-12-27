[@@@warning "+4"]

(** Permanent domains for research work; see the interface. *)

(* Where a worker is in its one use of a member: taken from the pool, given
   its work, and returned once the work has, or put back unused. *)
type phase = Taken | Given | Returned

type member = {
  wake : Condition.t;  (* Signalled, under the pool's lock, when work is given or the member should end. *)
  mutable claim : worker option;  (* The work given and not yet returned. *)
  mutable retired : bool;  (* Whether it is no longer one of the pool's members, to end once its work returns. *)
  mutable ending : bool;  (* Whether it should end rather than wait for more work, and awaits joining. *)
  mutable dead : bool;  (* Whether its domain can no longer take work. *)
  mutable domain : unit Domain.t option;  (* Set once its domain has started. *)
}

and worker = {
  pool : t;
  member : member;
  mutable link : worker option;  (* [Some] of itself, allocated before the worker is given work. *)
  mutable work : unit -> unit;
  mutable phase : phase;
  mutable failure : (exn * Printexc.raw_backtrace) option;  (* What the work raised. *)
}

(* Every field below is guarded by [lock], as are the members' and workers'
   mutable fields. *)
and t = {
  size : int;
  lock : Mutex.t;
  settled : Condition.t;  (* Broadcast when work returns. *)
  mutable waiting : member list;  (* Idle members. *)
  mutable busy : member list;  (* Members taken, or running work. *)
  mutable outside : int;  (* Domains outside the pool still running work. *)
  mutable ended : member list;  (* Domains that have ended, or are ending, and are yet to be joined. *)
  mutable spawned : int;  (* Domains ever started. *)
}

let create ~size =
  if size < 1 then invalid_arg "a research pool keeps at least one member";
  {size; lock = Mutex.create (); settled = Condition.create (); waiting = []; busy = []; outside = 0; ended = []; spawned = 0}

let locked pool action = Mutex.protect pool.lock action

let without member = List.filter (fun other -> other != member)

(* A member that will take no more work leaves the pool and is joined
   later. The caller holds the lock. *)
let leave_locked pool member =
  if not member.ending then (
    if member.retired then pool.outside <- pool.outside - 1
    else (pool.waiting <- without member pool.waiting; pool.busy <- without member pool.busy);
    member.retired <- true;
    member.ending <- true;
    pool.ended <- member :: pool.ended;
    Condition.signal member.wake)

(* A worker's work has returned, or it was put back unused: its member is
   idle again, or ends if it has left the pool. The caller holds the lock. *)
let settle_locked pool worker failure =
  let member = worker.member in
  worker.failure <- failure;
  worker.work <- ignore;
  worker.phase <- Returned;
  member.claim <- None;
  if member.retired then leave_locked pool member
  else (pool.busy <- without member pool.busy; pool.waiting <- member :: pool.waiting);
  Condition.broadcast pool.settled

let execute worker =
  match Graded.Runtime_memory.working worker.work with
  | () -> None
  | exception error -> Some (error, Printexc.get_raw_backtrace ())

(* A member waits for work at the idle boundary, runs it, and returns to
   wait, until it is told to end. Should waiting itself raise, as an
   interrupt delivered to this domain does, work already given still runs,
   and the member then leaves the pool, its domain ending with the
   exception. *)
let rec serve pool member =
  let next () =
    while Option.is_none member.claim && not member.ending do Condition.wait member.wake pool.lock done;
    if member.ending then None else member.claim in
  match Graded.Domain_budget.idle (fun () -> locked pool next) with
  | None -> ()
  | Some worker ->
      let failure = execute worker in
      locked pool (fun () -> settle_locked pool worker failure);
      serve pool member
  | exception error ->
      let backtrace = Printexc.get_raw_backtrace () in
      let given = locked pool (fun () ->
          member.dead <- true;
          if not member.retired then (
            pool.waiting <- without member pool.waiting;
            pool.busy <- without member pool.busy;
            member.retired <- true;
            pool.outside <- pool.outside + 1);
          member.claim) in
      Option.iter (fun worker -> let failure = execute worker in locked pool (fun () -> settle_locked pool worker failure)) given;
      locked pool (fun () -> leave_locked pool member);
      Printexc.raise_with_backtrace error backtrace

(* Join the domains that have ended. A domain joins the list just before it
   ends, so joining it waits only for its exit. *)
let reap pool =
  let ended = locked pool (fun () -> let ended = pool.ended in pool.ended <- []; ended) in
  List.iter (fun member ->
      match member.domain with
      | None -> ()
      | Some domain ->
          match Domain.join domain with
          | () -> ()
          | exception error ->
              (try Graded.Stderr_line.print ("graded: a pooled research domain ended with " ^ Printexc.to_string error)
               with Sys_error _ -> ())) ended

let claim pool member =
  let worker = {pool; member; link = None; work = ignore; phase = Taken; failure = None} in
  worker.link <- Some worker;
  worker

let take pool =
  reap pool;
  let reused = locked pool (fun () -> match pool.waiting with
      | member :: rest -> pool.waiting <- rest; pool.busy <- member :: pool.busy; Some member
      | [] -> None) in
  match reused with
  | Some member -> claim pool member
  | None ->
      let member = {wake = Condition.create (); claim = None; retired = false; ending = false; dead = false; domain = None} in
      let worker = claim pool member in
      (* A domain beyond the pool's size runs this work and ends. *)
      locked pool (fun () ->
          if List.length pool.waiting + List.length pool.busy < pool.size then pool.busy <- member :: pool.busy
          else (member.retired <- true; pool.outside <- pool.outside + 1));
      match Graded.Domain_budget.spawn (fun () -> serve pool member) with
      | domain ->
          let started = Some domain in
          locked pool (fun () -> member.domain <- started; pool.spawned <- pool.spawned + 1);
          worker
      | exception error ->
          let backtrace = Printexc.get_raw_backtrace () in
          locked pool (fun () ->
              if member.retired then pool.outside <- pool.outside - 1 else pool.busy <- without member pool.busy);
          Printexc.raise_with_backtrace error backtrace

let give worker work =
  let pool = worker.pool and member = worker.member in
  Mutex.lock pool.lock;
  match worker.phase with
  | Taken when not member.dead ->
      worker.work <- work;
      worker.phase <- Given;
      member.claim <- worker.link;
      Condition.signal member.wake;
      Mutex.unlock pool.lock
  | Taken -> Mutex.unlock pool.lock; Graded.Internal_error.violated "the pooled research domain ended before it was given work"
  | Given | Returned -> Mutex.unlock pool.lock; invalid_arg "Research_pool.give: the worker has already had work"

let put_back worker =
  let pool = worker.pool in
  locked pool (fun () -> match worker.phase with
      | Taken ->
          if worker.member.dead then worker.phase <- Returned
          else settle_locked pool worker None
      | Given | Returned -> invalid_arg "Research_pool.put_back: the worker has been given work")

let finished worker = locked worker.pool (fun () -> match worker.phase with
    | Returned -> true
    | Taken | Given -> false)

let await worker =
  let pool = worker.pool in
  let failure = locked pool (fun () ->
      (match worker.phase with
       | Taken -> invalid_arg "Research_pool.await: the worker has not been given work"
       | Given | Returned -> ());
      while (match worker.phase with Returned -> false | Taken | Given -> true) do
        Condition.wait pool.settled pool.lock
      done;
      worker.failure) in
  Option.iter (fun (error, backtrace) -> Printexc.raise_with_backtrace error backtrace) failure

let retire worker =
  let pool = worker.pool and member = worker.member in
  locked pool (fun () -> match worker.phase with
      | Taken -> invalid_arg "Research_pool.retire: the worker has not been given work"
      | Returned -> ()
      | Given ->
          if not member.retired then (
            pool.busy <- without member pool.busy;
            member.retired <- true;
            pool.outside <- pool.outside + 1))

let release pool =
  locked pool (fun () ->
      List.iter (leave_locked pool) pool.waiting;
      (* A member running work leaves the pool and ends with it; one taken
         but not yet given work stays its taker's. *)
      List.iter (fun member -> match member.claim with
          | Some _ -> member.retired <- true; pool.outside <- pool.outside + 1
          | None -> ()) pool.busy;
      pool.busy <- List.filter (fun member -> not member.retired) pool.busy);
  reap pool

type usage = {members : int; idle : int; retired : int; started : int}

let usage pool = locked pool (fun () ->
    {members = List.length pool.waiting + List.length pool.busy; idle = List.length pool.waiting;
     retired = pool.outside; started = pool.spawned})
