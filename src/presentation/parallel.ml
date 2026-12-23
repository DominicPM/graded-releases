[@@@warning "+4"]

(** Work shared among domains; see the interface. *)

(* Whether no more work may start beside [running] items or tasks already
   under way: while memory is pressured one runs at a time, and one always
   may, so that work never stops. The domains waiting are woken when one
   finishes. *)
let held running = running > 0 && Graded.Runtime_memory.pressured ()

let map ~jobs ?budget items f =
  (* Items are taken one at a time, under the lock, so that a sequence read
     from a file is read once and in order; results are kept by position.
     The next item is read before it is admitted, and waits for room in
     the budget as the item to start next, so that items start in order. *)
  let lock = Mutex.create () and finished = Condition.create () in
  let remaining = ref items and taken = ref 0 and running = ref 0 and weighing = ref 0 in
  let next = ref None and results = Hashtbl.create 1024 in
  let failed = Atomic.make false in
  let weight item = match budget with Some (_, weight) -> max 0 (weight item) | None -> 0 in
  let room item = match budget with
    | Some (bytes, _) -> !running = 0 || !weighing + weight item <= bytes
    | None -> true in
  let rec take () =
    if Atomic.get failed then None
    else match !next with
      | Some item when not (held !running) && room item ->
          next := None;
          let index = !taken in
          incr taken;
          incr running;
          weighing := !weighing + weight item;
          Some (index, item)
      | Some _ -> Condition.wait finished lock; take ()
      | None ->
          match !remaining () with
          | exception error -> Atomic.set failed true; Condition.broadcast finished; raise error
          | Seq.Nil -> None
          | Seq.Cons (item, rest) -> remaining := rest; next := Some item; take () in
  let take () = Mutex.protect lock take in
  let settle item record = Mutex.protect lock (fun () ->
      record ();
      decr running;
      weighing := !weighing - weight item;
      Condition.broadcast finished) in
  (* Once an item fails, no domain starts another. *)
  let rec work () =
    match take () with
    | None -> ()
    | Some (index, item) ->
        (match f item with
         | result -> settle item (fun () -> Hashtbl.replace results index result)
         | exception error ->
             let backtrace = Printexc.get_raw_backtrace () in
             settle item (fun () -> Atomic.set failed true);
             Printexc.raise_with_backtrace error backtrace);
        work () in
  let domains = ref [] and failure = ref None in
  let capture action =
    try action () with error ->
      if Option.is_none !failure then failure := Some (error, Printexc.get_raw_backtrace ()) in
  capture (fun () ->
      (* A domain that cannot be spawned fails the map: those already
         spawned take no further item. *)
      (try
         for _ = 1 to max 0 (jobs - 1) do
           domains := Graded.Domain_budget.spawn work :: !domains
         done
       with error ->
         let backtrace = Printexc.get_raw_backtrace () in
         Mutex.protect lock (fun () -> Atomic.set failed true; Condition.broadcast finished);
         Printexc.raise_with_backtrace error backtrace);
      work ());
  (* A join can raise its child's exception. Still join every other child:
     callers may release resources as soon as [map] returns or raises. *)
  List.iter (fun domain -> capture (fun () -> Domain.join domain)) (List.rev !domains);
  Option.iter (fun (error, backtrace) -> Printexc.raise_with_backtrace error backtrace) !failure;
  List.init !taken (Hashtbl.find results)

type pool = {
  tasks : (int * (unit -> unit)) Queue.t;
  (** Each task waiting, with its weight. *)
  capacity : int;
  budget : int option;
  lock : Mutex.t;
  changed : Condition.t;
  mutable closed : bool;
  mutable failure : (exn * Printexc.raw_backtrace) option;
  mutable running : int;
  mutable weighing : int;
  mutable workers : unit Domain.t list;
}

(* Whether the task at the front must wait for those running: memory is
   pressured, or it would take them beyond the budget. *)
let waits pool weight =
  held pool.running
  || match pool.budget with
     | Some budget -> pool.running > 0 && pool.weighing + weight > budget
     | None -> false

let rec serve pool =
  Mutex.lock pool.lock;
  while (Queue.is_empty pool.tasks && not pool.closed)
        || (not (Queue.is_empty pool.tasks) && Option.is_none pool.failure
            && waits pool (fst (Queue.peek pool.tasks))) do
    Condition.wait pool.changed pool.lock
  done;
  match Queue.take_opt pool.tasks with
  | None -> Mutex.unlock pool.lock
  | Some (weight, task) ->
      Condition.broadcast pool.changed;
      let skip = Option.is_some pool.failure in
      if not skip then (pool.running <- pool.running + 1; pool.weighing <- pool.weighing + weight);
      Mutex.unlock pool.lock;
      (* After a failure the remaining tasks are dropped unrun. *)
      if not skip then begin
        let failure = match task () with
          | () -> None
          | exception error -> Some (error, Printexc.get_raw_backtrace ()) in
        Mutex.protect pool.lock (fun () ->
            pool.running <- pool.running - 1;
            pool.weighing <- pool.weighing - weight;
            if Option.is_none pool.failure then pool.failure <- failure;
            Condition.broadcast pool.changed)
      end;
      serve pool

let pool ~workers ~capacity ?budget () =
  if workers < 1 || capacity < 1 then invalid_arg "Parallel.pool: no worker or no capacity";
  let pool = {tasks = Queue.create (); capacity; budget; lock = Mutex.create (); changed = Condition.create ();
              closed = false; failure = None; running = 0; weighing = 0; workers = []} in
  (try
     for _ = 1 to workers do
       pool.workers <- Graded.Domain_budget.spawn (fun () -> serve pool) :: pool.workers
     done
   with error ->
     Mutex.protect pool.lock (fun () -> pool.closed <- true; Condition.broadcast pool.changed);
     List.iter (fun worker -> try Domain.join worker with _ -> ()) pool.workers;
     raise error);
  pool

let submit pool ?(weight = 0) task =
  Mutex.lock pool.lock;
  while Queue.length pool.tasks >= pool.capacity && not pool.closed && Option.is_none pool.failure do
    Condition.wait pool.changed pool.lock
  done;
  let closed = pool.closed and failure = pool.failure in
  if not closed && Option.is_none failure then (Queue.add (max 0 weight, task) pool.tasks; Condition.broadcast pool.changed);
  Mutex.unlock pool.lock;
  if closed then invalid_arg "Parallel.submit: the pool is finished";
  Option.iter (fun (error, backtrace) -> Printexc.raise_with_backtrace error backtrace) failure

let stop pool =
  Mutex.protect pool.lock (fun () -> pool.closed <- true; Condition.broadcast pool.changed);
  List.iter Domain.join pool.workers;
  pool.workers <- []

let finish pool =
  stop pool;
  Option.iter (fun (error, backtrace) -> Printexc.raise_with_backtrace error backtrace) pool.failure

let abandon pool =
  Mutex.protect pool.lock (fun () -> Queue.clear pool.tasks);
  stop pool
