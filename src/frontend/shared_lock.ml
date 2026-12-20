[@@@warning "+4"]

(** A lock for long work whose waiters observe their own cancellation; see
    the interface. The mutex guards only the holder and the generation, and
    is never held while the caller's [on_wait], [poll] or action runs: they
    may raise, block or take other locks. *)

(* [generation] counts releases and wakes, so that a waiter that polled
   without the mutex can tell whether one happened meanwhile, and does not
   sleep through it. *)
type t = { mutex : Mutex.t; changed : Condition.t; mutable holder : string option; mutable generation : int }

let create () = {mutex = Mutex.create (); changed = Condition.create (); holder = None; generation = 0}

let signal lock =
  lock.generation <- lock.generation + 1;
  Condition.broadcast lock.changed

let release lock =
  (* No cleanup closure is allocated while unwinding a failed owner. *)
  Mutex.lock lock.mutex;
  lock.holder <- None;
  signal lock;
  Mutex.unlock lock.mutex

let with_lock ?(on_wait = ignore) ~poll ~holder lock action =
  let owned = ref false in
  let rec acquire ~notified =
    let busy = Mutex.protect lock.mutex (fun () ->
        match lock.holder with
        | None -> lock.holder <- Some holder; owned := true; None
        | Some current -> Some (current, lock.generation)) in
    match busy with
    | None -> ()
    | Some (current, seen) ->
        if not notified then on_wait current;
        poll ();
        Mutex.protect lock.mutex (fun () ->
            while lock.generation = seen do Condition.wait lock.changed lock.mutex done);
        acquire ~notified:true in
  Fun.protect ~finally:(fun () -> if !owned then release lock) (fun () ->
      acquire ~notified:false;
      action ())

let wake lock = Mutex.protect lock.mutex (fun () -> signal lock)

let holder lock = Mutex.protect lock.mutex (fun () -> lock.holder)

let attempt ?(nonblocking = false) ~holder lock action =
  let owned = ref false and guarded = ref false in
  Fun.protect ~finally:(fun () ->
      if !guarded then Mutex.unlock lock.mutex;
      if !owned then release lock) (fun () ->
      let acquired = if nonblocking then Mutex.try_lock lock.mutex else (Mutex.lock lock.mutex; true) in
      if not acquired then None
      else (
        guarded := true;
        let free = match lock.holder with
          | None -> lock.holder <- Some holder; owned := true; true
          | Some _ -> false in
        Mutex.unlock lock.mutex;
        guarded := false;
        if free then Some (action ()) else None))
