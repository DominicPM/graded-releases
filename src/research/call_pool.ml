[@@@warning "+4"]

(** The call worker pools; see the interface. *)

(* The fixed pool of call workers, shared by every connection of the
   process, and the calls queued for them. A worker is spawned when a call
   finds none free, up to the budget, and never ends, so that a call pays
   neither for creating a domain nor for setting its minor heap, which
   stops every domain for a collection. A call that finds every worker busy
   waits in the queue, in the order calls arrived, up to
   [Graded.Domain_budget.queued_calls] of them. The prompt workers are a
   second such pool, without a queue. *)
type handoff = Register_call | Enqueue_task | Take_task | Run_task

(* Handoff callbacks are fixed constructor failpoints, never MCP inputs. *)
type task = { run : (unit -> unit) -> unit; fail : exn -> unit; finish : unit -> unit; interrupt : unit -> unit;
              bytes : int; resident_bytes : int; before_handoff : handoff -> unit }

let byte_limit = 64 * 1024 * 1024

let create_task ~before_handoff ~fail ~finish ~interrupt ~bytes ~resident_bytes run =
  {run; fail; finish; interrupt; bytes; resident_bytes; before_handoff}

type submission = Accepted | Full | No_workers

module type POOL = sig
  val submit : task -> submission
  val withdraw : task -> bool
end

(* A pool of [Size.workers] domains, spawned as calls first need them, and
   the calls queued for them, at most [Size.queued]. *)
module Pool (Size : sig val workers : int val queued : int end) = struct
  type queue = { front : task list; back : task list; count : int; bytes : int; resident_bytes : int }

  let lock = Mutex.create ()
  let ready = Condition.create ()
  let tasks = ref {front = []; back = []; count = 0; bytes = 0; resident_bytes = 0}
  let spawned = ref 0

  (* Free workers include those spawned but not yet waiting, and those whose
     completed task released them before reporting its response. *)
  let waiting = ref 0

  let cycle () =
    (* All ownership state and protection exist before taking a task. Idle's
       cache/GC restoration also completes before removing anything queued. *)
    let owned = ref false in
    let release_locked () = if !owned then (owned := false; incr waiting) in
    let release () = Mutex.protect lock release_locked in
    let wait () = Graded.Domain_budget.idle (fun () -> Mutex.protect lock (fun () ->
        while (!tasks).count = 0 do Condition.wait ready lock done)) in
    let take_locked () =
      let queue = !tasks in
      if queue.count = 0 then None else
      let front, back = match queue.front with
        | [] -> List.rev queue.back, []
        | front -> front, queue.back in
      match front with
      | [] -> assert false
      | task :: front ->
          let result = Some task in
          let next = {front; back; count = queue.count - 1; bytes = queue.bytes - task.bytes;
                      resident_bytes = queue.resident_bytes - task.resident_bytes} in
          task.before_handoff Take_task;
          tasks := next;
          decr waiting;
          owned := true;
          result in
    let rec take () =
      wait ();
      match Mutex.protect lock take_locked with Some task -> task | None -> take () in
    let run () =
      let task = take () in
      (* The producer supplied this finalizer before queue publication. A
         stack handler also covers entry into the task's setup function. *)
      match Graded.Runtime_memory.working (fun () -> task.run release) with
      | () -> task.finish ()
      | exception Sys.Break -> release (); task.interrupt (); task.finish ()
      | exception exn ->
          release ();
          (match task.fail exn with
           | () -> task.finish ()
           | exception Sys.Break -> task.interrupt (); task.finish ()
           | exception error -> task.finish (); raise error) in
    Graded.Control_exception.cleanup_first ~finally:release run

  let retire_locked () = decr waiting; decr spawned; Condition.broadcast ready
  let retire () = Mutex.protect lock retire_locked

  let rec serve reported =
    (* The cycle releases/advertises its slot before raising. Guard reporting
       and backoff too: neither may silently remove permanent capacity. *)
    let reported = match cycle () with
      | () -> false
      | exception Sys.Break -> retire (); raise Sys.Break
      | exception error ->
          let unexpected = not (Graded.Control_exception.is_control error) in
          if unexpected && not reported then (
            try Graded.Stderr_line.print ("graded_mcp: a call worker failed: " ^ Printexc.to_string error) with
            | Sys.Break -> retire (); raise Sys.Break
            | _ -> ());
          (try Unix.sleepf 0.001 with
           | Sys.Break -> retire (); raise Sys.Break
           | _ -> ());
          reported || unexpected in
    serve reported

  (* Prepare every queue node and return value before publication. A failed
     allocation or failpoint leaves both the queue and its byte count intact. *)
  let submit (task : task) = Mutex.protect lock (fun () ->
      let queue = !tasks in
      if task.bytes > byte_limit - queue.bytes
         || task.resident_bytes > byte_limit - queue.resident_bytes then Full
      else
      let next = {queue with back = task :: queue.back; count = queue.count + 1; bytes = queue.bytes + task.bytes;
                             resident_bytes = queue.resident_bytes + task.resident_bytes} in
      let accept () =
        task.before_handoff Enqueue_task;
        tasks := next;
        Condition.signal ready;
        Accepted in
      let spawn () = !spawned < Size.workers
                     && (match Graded.Domain_budget.spawn (fun () -> serve false) with
                         | (_ : unit Domain.t) -> incr spawned; incr waiting; true
                         | exception exn when not (Graded.Control_exception.is_control exn) -> false) in
      if queue.count < !waiting || spawn () then accept ()
      else if !spawned = 0 then No_workers
      else if queue.count - !waiting < Size.queued then accept ()
      else Full)

  let withdraw task = Mutex.protect lock (fun () ->
      let queue = !tasks in
      let front = List.filter (fun queued -> queued != task) queue.front
      and back = List.filter (fun queued -> queued != task) queue.back in
      let count = List.length front + List.length back in
      let removed = count <> queue.count in
      if removed then (
        let next = {front; back; count; bytes = queue.bytes - task.bytes;
                    resident_bytes = queue.resident_bytes - task.resident_bytes} in
        tasks := next);
      removed)
end

module Workers : POOL = Pool (struct
    let workers = Graded.Domain_budget.call_workers
    let queued = Graded.Domain_budget.queued_calls
  end)

(* The calls that must answer promptly run apart from those the call
   workers run and queue for: a poll waiting for a job, a cancellation or a
   release must not wait behind the very work it watches or stops. None
   waits for a prompt worker. *)
module Prompt : POOL = Pool (struct
    let workers = Graded.Domain_budget.prompt_workers
    let queued = 0
  end)
