(** A long run's heartbeat answers a request off the signal's path and leaves the signal as it found it. *)
open Check

(* Signals are handled at the next poll point of the domain that runs. *)
let deliver signal =
  Unix.kill (Unix.getpid ()) signal;
  for _ = 1 to 1000 do ignore (Sys.opaque_identity (ref ())) done

(* Wait until the condition holds; the heartbeat answers within its poll. *)
let await description predicate =
  let deadline = patient_deadline () in
  while not (predicate ()) do
    if Deadline.expired deadline then failwith ("never reached: " ^ description);
    Unix.sleepf 0.01
  done

let () =
  run "a request during a watch is answered, and the earlier handler returns afterwards" (fun () ->
      let outside = ref 0 and requests = Atomic.make 0 in
      let previous = Sys.signal Sys.sigusr1 (Sys.Signal_handle (fun _ -> incr outside)) in
      Fun.protect ~finally:(fun () -> Sys.set_signal Sys.sigusr1 previous) (fun () ->
          let heartbeat = Heartbeat.start () in
          let result = Heartbeat.watch heartbeat ~quiet:ignore ~request:(fun _ -> Atomic.incr requests)
              (fun () -> deliver Sys.sigusr1; await "the request answered" (fun () -> Atomic.get requests > 0); 42) in
          check_eq "the action's result" ~show:string_of_int 42 result;
          check_eq "one request answered" ~show:string_of_int 1 (Atomic.get requests);
          check "the earlier handler saw nothing during the watch" (!outside = 0);
          deliver Sys.sigusr1;
          check_eq "the earlier handler answers again" ~show:string_of_int 1 !outside));
  run "a request may take a lock the interrupted code holds" (fun () ->
      (* A snapshot locks the trace that the checking code may hold when the
         signal arrives; the request waits for it rather than deadlocking. *)
      let held = Mutex.create () and answered = Atomic.make false in
      let heartbeat = Heartbeat.start () in
      Heartbeat.watch heartbeat ~quiet:ignore
        ~request:(fun _ -> Mutex.protect held (fun () -> Atomic.set answered true))
        (fun () ->
           Mutex.protect held (fun () -> deliver Sys.sigusr1);
           await "the request answered once the lock is free" (fun () -> Atomic.get answered)));
  run "a failing action still restores the handler" (fun () ->
      let heartbeat = Heartbeat.start () in
      let before = Sys.signal Sys.sigusr1 Sys.Signal_ignore in
      Fun.protect ~finally:(fun () -> Sys.set_signal Sys.sigusr1 before) (fun () ->
          (match Heartbeat.watch heartbeat ~quiet:ignore ~request:ignore (fun () -> failwith "inside") with
           | () -> check "the failure is raised" false
           | exception Failure message -> check_eq "the failure is raised" ~show:Fun.id "inside" message);
          check "the request handler is the earlier one" (Sys.signal Sys.sigusr1 Sys.Signal_ignore = Sys.Signal_ignore)));
  finish ()
