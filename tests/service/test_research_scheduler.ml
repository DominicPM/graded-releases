(** The research scheduler counts a job only once its domain runs, and
    answers work whose domain the runtime cannot spawn as a capacity error.
    The runtime's limit is reached by parking domains on a gate until it
    refuses one, so no case depends on timing. *)
open Graded_research
open Check
module J = Graded_wire.Json

(* A gate that parked domains wait at until it opens. *)
type gate = { mutex : Mutex.t; opened : Condition.t; mutable open_ : bool }

let gate () = {mutex = Mutex.create (); opened = Condition.create (); open_ = false}
let pass gate = Mutex.protect gate.mutex (fun () -> while not gate.open_ do Condition.wait gate.opened gate.mutex done)
let open_gate gate = Mutex.protect gate.mutex (fun () -> gate.open_ <- true; Condition.broadcast gate.opened)

(* Run [action] while every domain the runtime allows is taken. *)
let with_domains_exhausted action =
  let gate = gate () in
  let rec fill parked = match Domain.spawn (fun () -> pass gate) with
    | domain -> fill (domain :: parked)
    | exception Failure _ -> parked in
  let parked = fill [] in
  Fun.protect ~finally:(fun () -> open_gate gate; List.iter Domain.join parked) action

let code_of = function
  | Tool_failure.Failed failure -> failure.code
  | exn -> Tool_failure.Code.Diagnostic (Printexc.to_string exn)

(* Wait, without sleeping, until the condition holds. *)
let await description predicate =
  let deadline = patient_deadline () in
  while not (predicate ()) do
    if Deadline.expired deadline then failwith ("never reached: " ^ description);
    Domain.cpu_relax ()
  done

(* The terminal result of a job's work, as its status reports it. *)
let of_outcome action = match action () with
  | () -> Ok J.Null
  | exception Tool_failure.Failed failure -> Error failure

let field name status = J.member_opt name status

let failure_code status = Option.bind (field "failure" status) (J.member_opt "code")

(* A job's status once it has finished. *)
let finished job =
  Research_scheduler.await_job job ~seconds:patience ~cancelled:(fun () -> false);
  if Research_scheduler.job_running job then failwith "the job never finished";
  Research_scheduler.join_job job;
  Research_scheduler.job_status "test" job

(* The connections whose operations the cases run, in the order they were made. *)
let owner_one = Research_owner.fresh ()
let owner_two = Research_owner.fresh ()
let owner_three = Research_owner.fresh ()

let refused_for_capacity name action =
  match action () with
  | _ -> check (name ^ " is refused") false
  | exception exn -> check_eq name ~show:Tool_failure.Code.to_string Capacity (code_of exn)

let run_operation scheduler ?(seconds = 600) ?(cancelled = fun () -> false) ?(discard = ignore) ?indeterminate work =
  Research_scheduler.run scheduler ?indeterminate ~owner:owner_one ~tool:"probe" ~steps:1 ~seconds ~cancelled ~discard work

let descriptors () =
  let path = if Sys.file_exists "/proc/self/fd" then "/proc/self/fd" else "/dev/fd" in
  Array.length (Sys.readdir path)

let () =
  run "operation publication and retirement faults release every ownership field" (fun () ->
      let module R = Research_scheduler in
      let phases = [R.For_test.Pipe_created; Pipe_ready; Queued; Before_admission; Admitted; Worker_taken; Worker_started; Retired] in
      let faults = [Out_of_memory; Stack_overflow; Graded.Search_control.Cancelled; Failure "operation ownership"; Sys.Break] in
      let weak = Weak.create (List.length phases * List.length faults) and kept = ref [] in
      List.iteri (fun phase_index phase -> List.iteri (fun fault_index fault ->
          let scheduler = R.create ~grace:1. ~capacity:1 () in
          let table = Research_handles.create ~kind:(fun _ -> "source") ~retains:(fun source -> [Research_handles.source source]) () in
          let owner = Research_handles.open_session table in
          let index = phase_index * List.length faults + fault_index in
          let before = descriptors () and completed = ref 0 and discarded = ref 0 and ran = Atomic.make false in
          let exercise () =
            let source = Graded.Source.make ~uri:"memory:///operation-owner" ~version:index (String.make 65536 'o') in
            Weak.set weak index (Some source);
            let checkpoint current =
              ignore (Sys.opaque_identity source);
              if phase = current then raise fault in
            R.For_test.with_checkpoint checkpoint (fun () ->
                R.run scheduler ~owner ~tool:"ownership" ~steps:7 ~seconds:600 ~cancelled:(fun () -> false)
                  ~complete:(fun attempt -> incr completed; Research_handles.complete table attempt)
                  ~discard:(fun attempt -> incr discarded; Research_handles.discard table attempt)
                  (fun attempt ->
                    Atomic.set ran true;
                    kept := attempt :: !kept;
                    R.set_progress attempt (fun () -> J.String (Graded.Source.text source));
                    Research_handles.with_current (Some owner) (fun () -> ignore (Research_handles.add table source)))) in
          check "the exact control or foreign publication/retirement error survives"
            (match exercise () with () -> false | exception error -> error == fault);
          let load = R.load scheduler ~owner in
          check "faulted ownership releases queued/running counts, reservations and callbacks"
            (load.active = 0 && load.queued = 0 && load.own_running = 0 && load.own_queued = 0
             && List.assoc "reservedSteps" (R.status scheduler ~owner) = J.integer 0);
          check "failed results never complete or leak their created handles"
            (!completed = 0 && Research_handles.total table = 0 && Research_handles.pending_attempts table = 0
             && !discarded = (match phase with R.For_test.Retired | Worker_taken | Worker_started -> 1 | _ -> 0));
          check "pre-work publication errors never enter user work"
            (Atomic.get ran = (phase = R.For_test.Retired));
          check "another operation can immediately consume the recovered slot"
            (run_operation scheduler (fun _ -> 42) = 42);
          check "fault cleanup closes both wake descriptors" (descriptors () = before);
          ignore (Research_handles.end_session table owner)) faults) phases;
      Gc.full_major (); Gc.full_major ();
      for index = 0 to Weak.length weak - 1 do
        check "retired attempts retain no source callbacks even when the attempt itself is retained" (not (Weak.check weak index))
      done;
      List.iter (fun attempt ->
          check "a late progress setter cannot reopen retired ownership"
            (try R.set_progress attempt (fun () -> J.Null); false with Graded.Search_control.Cancelled -> true)) !kept);

  run "parent setup, heartbeat and stop faults account live workers until cleanup ends" (fun () ->
      let module R = Research_scheduler in
      let faults = [Out_of_memory; Stack_overflow; Graded.Search_control.Cancelled;
                    Failure "parent callback"; Sys.Break] in
      let cases = List.map (fun error -> "setup", error) faults
          @ List.map (fun error -> "stop", error) faults @ ["heartbeat", Out_of_memory] in
      let weak = Weak.create (List.length cases) in
      List.iteri (fun index (phase, fault) ->
          let scheduler = R.create ~grace:1. ~capacity:1 () in
          let held = gate () and entered = Atomic.make false and wake_count = ref 0 in
          let before = descriptors () and kept = ref None in
          let exercise () =
            let source = Graded.Source.make ~uri:"memory:///parent-failure" ~version:index (String.make 65536 'p') in
            Weak.set weak index (Some source);
            let checkpoint = function
              | R.For_test.Parent_waiting when phase = "setup" ->
                  await "the gated child work" (fun () -> Atomic.get entered);
                  raise fault
              | _ -> () in
            let on_stop () =
              incr wake_count;
              ignore (R.status scheduler ~owner:owner_one);
              if phase = "stop" then raise fault in
            let heartbeat ~admitted:_ ~counted:_ =
              ignore (R.status scheduler ~owner:owner_one);
              if phase = "heartbeat" then raise fault in
            R.For_test.with_checkpoint checkpoint (fun () ->
                R.run ~on_stop ~heartbeat scheduler ~owner:owner_one ~tool:"parent failure" ~steps:3 ~seconds:600
                  ~cancelled:(fun () -> phase = "stop" && Atomic.get entered) ~discard:ignore
                  (fun attempt ->
                    kept := Some attempt;
                    R.set_progress attempt (fun () -> J.String (Graded.Source.text source));
                    Atomic.set entered true;
                    pass held;
                    ignore (Sys.opaque_identity source))) in
          Fun.protect ~finally:(fun () -> open_gate held) (fun () ->
              check "parent faults preserve the exact original control or foreign exception"
                (match exercise () with () -> false | exception error -> error == fault);
              let load = R.load scheduler ~owner:owner_one in
              check "a detached live child is counted even with zero active or queued work"
                (load.active = 0 && load.queued = 0 && load.abandoned = 1 && load.own_abandoned = 1);
              check "stop flags are set before the failed parent returns"
                (R.stopping (Option.get !kept) && R.abandoned (Option.get !kept));
              check "a wake callback is attempted once, unlocked, even if it fails" (!wake_count = 1);
              check "a still-running child legitimately owns its source" (Weak.check weak index);
              open_gate held;
              await "abandoned child finalization" (fun () -> (R.load scheduler ~owner:owner_one).abandoned = 0);
              await "abandoned source collection" (fun () -> Gc.full_major (); not (Weak.check weak index));
              check "finished abandoned work releases descriptors and capacity"
                (descriptors () = before && run_operation scheduler (fun _ -> 42) = 42))
        ) cases);

  run "failed parents cannot escape the abandoned-worker quota" (fun () ->
      let module R = Research_scheduler in
      let scheduler = R.create ~grace:1. ~capacity:1 () in
      let held = gate () and entered = Atomic.make 0 and before = descriptors () in
      let start index =
        let checkpoint = function
          | R.For_test.Parent_waiting ->
              await "the uncooperative child" (fun () -> Atomic.get entered > index);
              raise Out_of_memory
          | _ -> () in
        check "each early parent failure is exhausted after safe worker transfer"
          (try R.For_test.with_checkpoint checkpoint (fun () ->
               run_operation scheduler (fun _ -> Atomic.incr entered; pass held)); false
           with Out_of_memory -> true) in
      Fun.protect ~finally:(fun () -> open_gate held) (fun () ->
          for index = 0 to Graded.Domain_budget.abandoned - 1 do start index done;
          let load = R.load scheduler ~owner:owner_one in
          check "all detached live children count against the normal tolerance"
            (load.active = 0 && load.abandoned = Graded.Domain_budget.abandoned);
          let rejected = try ignore (run_operation scheduler (fun _ -> ())); false
            with Tool_failure.Failed failure -> failure.code = Research_unavailable in
          check "the next request is refused before starting another child" rejected;
          open_gate held;
          await "every detached worker ending" (fun () -> (R.load scheduler ~owner:owner_one).abandoned = 0);
          check "worker completion restores the full quota without negative counts"
            (run_operation scheduler (fun _ -> 42) = 42 && (R.load scheduler ~owner:owner_one).abandoned = 0);
          check "quota failures close every pipe when children have ended" (descriptors () = before)));

  run "failed admission or retirement cannot strand an unrelated queued caller" (fun () ->
      let module R = Research_scheduler in
      List.iter (fun phase ->
          let scheduler = R.create ~grace:1. ~capacity:1 () in
          let held = gate () and entered = Atomic.make false and injected = Atomic.make false in
          let fault = Out_of_memory in
          let checkpoint current =
            if current = phase && Atomic.compare_and_set injected false true then raise fault in
          let run owner ?(check = false) action =
            let execute () = R.run scheduler ~owner ~tool:"queue recovery" ~steps:3 ~seconds:600
                ~cancelled:(fun () -> false) ~discard:ignore action in
            try (if check then R.For_test.with_checkpoint checkpoint execute else execute ()); Ok ()
            with error -> Error error in
          let first = Graded.Domain_budget.spawn (fun () -> run owner_one ~check:(phase = R.For_test.Retired)
              (fun _ -> Atomic.set entered true; pass held)) in
          await "the first operation" (fun () -> Atomic.get entered);
          let second = Graded.Domain_budget.spawn (fun () -> run owner_two ~check:(phase = R.For_test.Before_admission) (fun _ -> ())) in
          await "a queued caller" (fun () -> (R.load scheduler ~owner:owner_two).queued = 1);
          let third = Graded.Domain_budget.spawn (fun () -> run owner_three (fun _ -> ())) in
          await "two queued callers" (fun () -> (R.load scheduler ~owner:owner_three).queued = 2);
          open_gate held;
          let a = Domain.join first and b = Domain.join second and c = Domain.join third in
          let exact = function Error error -> error == fault | Ok () -> false in
          check "the injection reaches only its owning caller"
            (Atomic.get injected && (if phase = R.For_test.Retired then exact a && b = Ok () else a = Ok () && exact b)
             && c = Ok ());
          let load = R.load scheduler ~owner:owner_three in
          check "queued callers recover without a new submission to wake admission"
            (load.active = 0 && load.queued = 0 && List.assoc "reservedSteps" (R.status scheduler ~owner:owner_three) = J.integer 0))
        [R.For_test.Before_admission; Retired]);

  let scheduler = Research_scheduler.create ~grace:1. ~capacity:2 () in
  run "work whose domain cannot be spawned is a capacity error" (fun () ->
      Research_scheduler.release_domains ();
      with_domains_exhausted (fun () ->
          refused_for_capacity "an operation" (fun () ->
              Research_scheduler.run scheduler ~owner:owner_one ~tool:"probe" ~steps:1 ~seconds:600
                ~cancelled:(fun () -> false) ~discard:ignore (fun _ -> ()));
          refused_for_capacity "a job" (fun () -> Research_scheduler.start_job scheduler (fun _ -> Ok J.Null)));
      check_eq "a refused operation leaves no pooled domain behind" ~show:string_of_int 0
        (Research_scheduler.For_test.attempt_domains ()).members;
      check_eq "an operation runs once domains are free" ~show:string_of_int 7 (run_operation scheduler (fun _ -> 7));
      with_domains_exhausted (fun () ->
          check_eq "an idle pooled domain runs an operation while the runtime refuses new ones" ~show:string_of_int 9
            (run_operation scheduler (fun _ -> 9))));

  run "jobs share pooled domains, as do their operations, each setting its minor heap once" (fun () ->
      let module R = Research_scheduler in
      let scheduler = R.create ~grace:1. ~capacity:1 () in
      R.release_domains ();
      let jobs = R.For_test.job_domains () and attempts = R.For_test.attempt_domains () and heaps = Atomic.make 0 in
      let count = function Graded.Domain_budget.For_test.Before_heap -> Atomic.incr heaps | Before_seed | Before_commit -> () in
      Graded.Domain_budget.For_test.with_startup count (fun () ->
          for index = 1 to 5 do
            let job = R.start_job scheduler (fun job ->
                Ok (J.integer (R.run ~job scheduler ~owner:owner_one ~tool:"probe" ~steps:1 ~seconds:600
                                 ~cancelled:(fun () -> false) ~discard:ignore (fun _ -> index)))) in
            check "each job completes with its operation's value" (field "result" (finished job) = Some (J.integer index))
          done);
      (* The startup hook is this domain's: it sees the job domain started
         here, not the attempt domain the job's own domain starts. *)
      check_eq "five jobs set the minor heap of one job domain" ~show:string_of_int 1 (Atomic.get heaps);
      check "one job domain was started, and is idle again"
        (let after = R.For_test.job_domains () in after.started = jobs.started + 1 && after.members = 1 && after.idle = 1);
      check "and their operations one attempt domain"
        ((R.For_test.attempt_domains ()).started = attempts.started + 1);
      R.release_domains ();
      check "releasing ends both pools' domains"
        ((R.For_test.job_domains ()).members = 0 && (R.For_test.attempt_domains ()).members = 0));

  run "operations share pooled domains, each of which sets its minor heap once" (fun () ->
      let module R = Research_scheduler in
      let scheduler = R.create ~grace:1. ~capacity:1 () in
      R.release_domains ();
      let before = R.For_test.attempt_domains () and heaps = Atomic.make 0 in
      let count = function Graded.Domain_budget.For_test.Before_heap -> Atomic.incr heaps | Before_seed | Before_commit -> () in
      Graded.Domain_budget.For_test.with_startup count (fun () ->
          for index = 1 to 20 do
            check_eq "each operation returns its value" ~show:string_of_int index (run_operation scheduler (fun _ -> index))
          done);
      check_eq "twenty operations set a minor heap once" ~show:string_of_int 1 (Atomic.get heaps);
      let after = R.For_test.attempt_domains () in
      check "one attempt domain was started, and is idle again"
        (after.started = before.started + 1 && after.members = 1 && after.idle = 1));

  run "an abandoned attempt's domain leaves the pool, is replaced, and is never awaited" (fun () ->
      let module R = Research_scheduler in
      let scheduler = R.create ~grace:0. ~capacity:2 () in
      R.release_domains ();
      let before = R.For_test.attempt_domains () and held = gate () in
      (match run_operation scheduler ~seconds:0 (fun _ -> pass held) with
       | () -> check "an operation ignoring its stop is abandoned" false
       | exception Tool_failure.Failed failure -> check_eq "it times out" ~show:Tool_failure.Code.to_string Research_timeout failure.code);
      let abandoned = R.For_test.attempt_domains () in
      check "its domain has left the pool and still runs"
        (abandoned.members = 0 && abandoned.retired = before.retired + 1);
      check_eq "another operation runs meanwhile" ~show:string_of_int 42 (run_operation scheduler (fun _ -> 42));
      let replaced = R.For_test.attempt_domains () in
      check "on a domain started in its place"
        (replaced.started = before.started + 2 && replaced.members = 1 && replaced.idle = 1);
      R.release_domains ();
      check "releasing the pool waits for no abandoned work"
        ((R.For_test.attempt_domains ()).retired = before.retired + 1);
      open_gate held;
      await "the abandoned work ends" (fun () ->
          (R.load scheduler ~owner:owner_one).abandoned = 0 && (R.For_test.attempt_domains ()).retired = before.retired);
      R.release_domains ();
      check "every attempt domain has ended" ((R.For_test.attempt_domains ()).members = 0));
  run "a job refused for capacity is not counted" (fun () ->
      let gate = gate () in
      let jobs = List.init Research_scheduler.max_jobs (fun _ ->
          Research_scheduler.start_job scheduler (fun _ -> pass gate; Ok J.Null)) in
      check_eq "one job beyond the limit is refused, retryably" ~show:Tool_failure.Code.to_string Job_limit
        (match Research_scheduler.start_job scheduler (fun _ -> Ok J.Null) with
         | _ -> Tool_failure.Code.Diagnostic "accepted"
         | exception (Tool_failure.Failed failure as exn) when failure.retryable -> code_of exn);
      open_gate gate;
      Research_scheduler.stop_jobs jobs;
      check "every job completed" (List.for_all (fun job -> not (Research_scheduler.job_running job)) jobs));
  run "a scheduler is idle only while no job runs" (fun () ->
      check "a scheduler with nothing to do is idle" (Research_scheduler.idle scheduler);
      let gate = gate () in
      let job = Research_scheduler.start_job scheduler (fun _ -> pass gate; Ok J.Null) in
      check "a running job keeps it busy" (not (Research_scheduler.idle scheduler));
      open_gate gate;
      Research_scheduler.stop_jobs [job];
      check "it is idle again once the job ends" (Research_scheduler.idle scheduler));
  run "job ownership admission precedes all work" (fun () ->
      let ran = Atomic.make false in
      fails_with "a quota refusal starts no work" "quota"
          (fun () -> Research_scheduler.start_job ~admit:(fun _ -> failwith "quota") scheduler
              (fun _ -> Atomic.set ran true; Ok J.Null));
      check "a quota refusal starts no work" (not (Atomic.get ran)));

  run "failed parent handoffs put the job's domain back unused without consuming a job slot" (fun () ->
      let scheduler = Research_scheduler.create ~grace:1. ~capacity:1 () in
      List.iter (fun exn ->
          let admitted = ref None and ran = Atomic.make false in
          let propagated = try
              ignore (Research_scheduler.start_job scheduler ~admit:(fun job -> admitted := Some job)
                  ~before_start_commit:(fun () ->
                    ignore (Research_scheduler.status scheduler ~owner:owner_one);
                    raise exn)
                  (fun _ -> Atomic.set ran true; Ok J.Null)); false
            with caught -> caught == exn in
          let job = Option.get !admitted in
          check "the parent fault propagates once the job has reached a terminal state"
            (propagated && not (Research_scheduler.job_running job) && Research_scheduler.job_cancelled job);
          check "the job's domain cannot run user work before ownership commits" (not (Atomic.get ran));
          Research_scheduler.join_job job)
        [Out_of_memory; Stack_overflow; Graded.Search_control.Cancelled; Failure "handoff refused"];
      (* Filling precisely the normal quota detects both leaked positive
         counts and a child/parent double-departure making the count negative. *)
      let held = gate () and jobs = ref [] in
      Fun.protect ~finally:(fun () -> open_gate held; Research_scheduler.stop_jobs !jobs) (fun () ->
          for _ = 1 to Research_scheduler.max_jobs do
            let job = Research_scheduler.start_job scheduler (fun _ -> pass held; Ok J.Null) in
            jobs := job :: !jobs
          done;
          let refused = match Research_scheduler.start_job scheduler (fun _ -> pass held; Ok J.Null) with
            | job -> jobs := job :: !jobs; false
            | exception Tool_failure.Failed failure -> failure.code = Job_limit in
          check "the full quota recovers with neither leaked nor negative job counts" refused));

  run "an owner ending before the start handoff leaves no running work or retained handle" (fun () ->
      let scheduler = Research_scheduler.create ~grace:1. ~capacity:1 () in
      let table = Research_handles.create ~kind:(fun _ -> "job") ~weight:(fun _ -> 1024 * 1024) () in
      let owner = Research_handles.open_session table in
      Research_handles.set_current (Some owner);
      let admitted = ref None and ran = Atomic.make false in
      let stopped = try
          ignore (Research_scheduler.start_job scheduler
              ~admit:(fun job -> admitted := Some job; ignore (Research_handles.add table job))
              ~before_start_commit:(fun () ->
                Research_scheduler.stop_jobs (Research_handles.end_session table owner))
              (fun _ -> Atomic.set ran true; Ok J.Null)); false
        with Graded.Search_control.Cancelled -> true in
      let job = Option.get !admitted in
      check "session closure aborts the job before its work is handed over"
        (stopped && not (Atomic.get ran) && not (Research_scheduler.job_running job));
      check "session closure releases the admitted quota and handle"
        (Research_handles.total table = 0 && Research_handles.retained_bytes table = 0
         && Research_handles.sessions table = 0);
      Research_scheduler.join_job job;
      Research_handles.set_current None);

  run "terminal retention runs without the scheduler lock and before publication" (fun () ->
      let scheduler = Research_scheduler.create ~grace:1. ~capacity:1 () in
      let observed = Atomic.make false and owned = ref None in
      let job = Research_scheduler.start_job scheduler ~admit:(fun job -> owned := Some job)
          ~retain:(fun _ ->
            ignore (Research_scheduler.status scheduler ~owner:owner_one);
            if not (Research_scheduler.job_running (Option.get !owned)) then failwith "published before retention";
            Atomic.set observed true)
          (fun _ -> Ok (J.Object [])) in
      Research_scheduler.await_job job ~seconds:patience ~cancelled:(fun () -> false);
      let finished = not (Research_scheduler.job_running job) in
      check "retention precedes terminal publication without a lock cycle" (finished && Atomic.get observed);
      if finished then Research_scheduler.join_job job);

  run "a job's failure is its cancellation exactly when its code says so" (fun () ->
      let scheduler = Research_scheduler.create ~grace:1. ~capacity:1 () in
      let ended code = finished (Research_scheduler.start_job scheduler (fun _ -> Error (Tool_failure.make code "ended"))) in
      let status code = J.member_opt "status" (ended code) in
      check "a cancelled failure is the job's cancellation" (status Research_cancelled = Some (J.String "cancelled"));
      check "any other failure fails it"
        (status Research_aborted = Some (J.String "failed") && status Internal_exception = Some (J.String "failed")));
  run "refused terminal storage never retains the full payload" (fun () ->
      List.iter (fun (exn, expected) ->
          let scheduler = Research_scheduler.create ~grace:1. ~capacity:1 () in
          let weak = Weak.create 1 in
          let job = Research_scheduler.start_job scheduler ~retain:(fun _ -> raise exn) (fun job ->
              let payload = J.Array (List.init 5000 (fun index -> J.integer index)) in
              Weak.set weak 0 (Some payload);
              Research_scheduler.set_job_progress job (fun () -> payload);
              Ok payload) in
          Research_scheduler.await_job job ~seconds:patience ~cancelled:(fun () -> false);
          Research_scheduler.join_job job;
          let status = Research_scheduler.job_status "refused" job in
          check_eq "the retention failure preserves its stable code" ~show:(fun value -> J.encode value)
            (J.String expected) (J.member "code" (J.member "failure" status));
          check "terminal failure clears its progress callback" (J.member "progress" status = J.Null);
          Gc.full_major (); Gc.full_major ();
          check "a refused payload is collectible while its compact failure remains" (not (Weak.check weak 0)))
        [Tool_failure.Failed (Tool_failure.make Handle_memory_limit "full"), "handle.memory_limit";
         Out_of_memory, "resource.memory_exhausted";
         Graded.Search_control.Cancelled, "research.cancelled";
         Graded.Refusal.Refused {origin = Graded.Refusal.Not_applicable; reason = "a refused retention"}, "operation.failed";
         Failure "foreign callback fault", "internal.exception"]);

  run "a completed payload cannot exceed its owner's existing reservations" (fun () ->
      let table = Research_handles.create ~kind:(fun _ -> "reservation") ~weight:Fun.id () in
      let owner = Research_handles.open_session table in
      Research_handles.set_current (Some owner);
      let base = 1024 * 1024 in
      let input = Research_handles.add table (Research_handles.owner_byte_limit - base) in
      let token = ref None and weak = Weak.create 1 in
      let scheduler = Research_scheduler.create ~grace:1. ~capacity:1 () in
      let job = Research_scheduler.start_job scheduler
          ~admit:(fun _ -> token := Some (Research_handles.add table base))
          ~retain:(fun value ->
            let bytes = J.retained_bytes ~max_bytes:(Research_handles.owner_byte_limit - base) value in
            Research_handles.resize table (Option.get !token) ~weight:(base + bytes))
          (fun _ ->
            Research_handles.set_current (Some owner);
            let payload = J.Array (List.init 5000 (fun index -> J.integer index)) in
            Weak.set weak 0 (Some payload);
            Ok payload) in
      Research_scheduler.await_job job ~seconds:patience ~cancelled:(fun () -> false);
      Research_scheduler.join_job job;
      let status = Research_scheduler.job_status "quota" job in
      check "the owner quota refuses terminal publication"
        (J.member "code" (J.member "failure" status) = J.String "handle.memory_limit");
      check "refusal keeps the original reservations and input handle intact"
        (Research_handles.retained_bytes table = Research_handles.owner_byte_limit
         && Research_handles.get table input = Research_handles.owner_byte_limit - base);
      (try raise Exit with Exit -> ());
      Gc.full_major (); Gc.full_major ();
      check "quota refusal does not store the rejected full result" (not (Weak.check weak 0));
      Research_handles.remove table (Option.get !token);
      Research_handles.remove table input;
      check "both input and job charges remain releasable" (Research_handles.retained_bytes table = 0);
      ignore (Research_handles.end_session table owner);
      Research_handles.set_current None);

  run "terminal background payloads have a retention bound" (fun () ->
      let job = Research_scheduler.start_job scheduler (fun _ -> Ok (J.String (String.make (1024 * 1024) 'x'))) in
      Research_scheduler.await_job job ~seconds:patience ~cancelled:(fun () -> false);
      Research_scheduler.join_job job;
      check "an oversized result is a compact terminal failure"
        (Option.bind (J.member_opt "failure" (Research_scheduler.job_status "test" job)) (J.member_opt "code")
         = Some (J.String "response.unencodable")));

  run "an escaped cancellation finishes a background job" (fun () ->
      let started = Atomic.make false in
      let job = Research_scheduler.start_job scheduler (fun job ->
          Atomic.set started true;
          await "job cancellation" (fun () -> Research_scheduler.job_cancelled job);
          raise Graded.Search_control.Cancelled) in
      await "job started" (fun () -> Atomic.get started);
      Research_scheduler.cancel_job job;
      Research_scheduler.await_job job ~seconds:patience ~cancelled:(fun () -> false);
      let finished = not (Research_scheduler.job_running job) in
      let status = Research_scheduler.job_status "test" job in
      (try Research_scheduler.stop_jobs [job] with Graded.Search_control.Cancelled -> ());
      check "the cancelled worker does not leave a permanently running handle" finished;
      check "its status reports cancellation"
        (J.member_opt "status" status = Some (J.String "cancelled")
         && Option.bind (J.member_opt "failure" status) (J.member_opt "code") = Some (J.String "research.cancelled")));

  run "running out of memory fails the job alone, and an interrupt propagates on join" (fun () ->
      let job = Research_scheduler.start_job scheduler (fun _ -> raise Out_of_memory) in
      await "out-of-memory job finished" (fun () -> not (Research_scheduler.job_running job));
      Research_scheduler.join_job job;
      let failure = Option.bind (J.member_opt "failure" (Research_scheduler.job_status "test" job)) (J.member_opt "code") in
      check "running out of memory is the job's retryable failure"
        (failure = Some (J.String "resource.memory_exhausted"));
      let job = Research_scheduler.start_job scheduler (fun _ -> raise Sys.Break) in
      await "interrupted job finished" (fun () -> not (Research_scheduler.job_running job));
      let finished = not (Research_scheduler.job_running job) in
      let propagated = try Research_scheduler.join_job job; false with exn -> exn = Sys.Break in
      check "an interrupt finishes its handle" finished;
      check "an interrupt still propagates" propagated);

  run "successful and failed operations close their wake pipes" (fun () ->
      let scheduler = Research_scheduler.create ~grace:1. ~capacity:1 () in
      check_eq "a successful operation returns its value" ~show:string_of_int 17
        (run_operation scheduler (fun _ -> 17));
      let discarded = Atomic.make 0 in
      (match run_operation scheduler ~discard:(fun _ -> ignore (Atomic.fetch_and_add discarded 1))
               (fun _ -> raise Exit) with
       | _ -> check "a failed operation does not return" false
       | exception Exit -> ());
      check_eq "a failed operation is discarded once" ~show:string_of_int 1 (Atomic.get discarded));
  run "an abandoned operation may finish after its caller closes the wake pipe" (fun () ->
      let scheduler = Research_scheduler.create ~grace:0. ~capacity:1 () in
      let held = gate () and discarded = Atomic.make 0 in
      (match run_operation scheduler ~seconds:0
               ~discard:(fun _ -> ignore (Atomic.fetch_and_add discarded 1)) (fun _ -> pass held) with
       | _ -> check "an operation past its limit does not return" false
       | exception Tool_failure.Failed failure ->
           check_eq "the abandoned operation times out" ~show:Tool_failure.Code.to_string Research_timeout failure.code);
      check_eq "the caller discards the abandoned attempt" ~show:string_of_int 1 (Atomic.get discarded);
      open_gate held;
      await "the late worker closed its wake pipe and discarded its result"
        (fun () -> Atomic.get discarded = 2);
      await "the completed worker retiring" (fun () -> (Research_scheduler.load scheduler ~owner:owner_one).abandoned = 0);
      check_eq "the completed worker is no longer abandoned" ~show:string_of_int 0
        (Research_scheduler.load scheduler ~owner:owner_one).abandoned);
  run "an operation with effects of its own is abandoned with an indeterminate outcome" (fun () ->
      (* An application writing files may have written, or still write,
         when it is abandoned: its failure must not claim that what it
         produces is discarded. *)
      let scheduler = Research_scheduler.create ~grace:0. ~capacity:1 () in
      let held = gate () in
      (match run_operation scheduler ~seconds:0 ~indeterminate:"apply it again" (fun _ -> pass held) with
       | _ -> check "an operation past its limit does not return" false
       | exception Tool_failure.Failed failure ->
           check "the failure says the outcome is indeterminate"
             (contains failure.error "it may still finish, so its outcome is indeterminate; apply it again");
           check "the failure does not claim its products are discarded"
             (not (contains failure.error "discarded")));
      open_gate held;
      await "the abandoned worker retiring" (fun () -> (Research_scheduler.load scheduler ~owner:owner_one).abandoned = 0));
  run "a lone connection runs every operation, and half while another is attached or waits" (fun () ->
      let scheduler = Research_scheduler.create ~grace:1. ~capacity:4 () in
      let submit owner gate count = List.init count (fun _ -> Domain.spawn (fun () ->
          Research_scheduler.run scheduler ~owner ~tool:"probe" ~steps:1 ~seconds:600
            ~cancelled:(fun () -> false) ~discard:ignore (fun _ -> pass gate))) in
      let field owner key = List.assoc key (Research_scheduler.status scheduler ~owner) in
      let counts expected_active expected_queued () =
        field owner_one "activeOperations" = J.integer expected_active && field owner_one "queuedOperations" = J.integer expected_queued in
      let first = gate () and other = gate () and later = gate () in
      let alone = submit owner_one first 4 in
      await "four operations of a lone connection running" (counts 4 0);
      check "a lone connection may run every operation" (field owner_one "connectionCapacity" = J.integer 4);
      Research_scheduler.attach scheduler owner_three;
      check "an idle attached connection halves the share" (field owner_one "connectionCapacity" = J.integer 2);
      Research_scheduler.detach scheduler owner_three;
      check "and its departure restores it" (field owner_one "connectionCapacity" = J.integer 4);
      let competing = submit owner_two other 1 in
      await "the other connection's operation queued" (counts 4 1);
      check "each connection may run half while another's wait"
        (field owner_one "connectionCapacity" = J.integer 2 && field owner_two "connectionCapacity" = J.integer 2);
      open_gate first;
      List.iter Domain.join alone;
      await "the other connection's operation admitted" (counts 1 0);
      let again = submit owner_one later 3 in
      (* Two run beside the other's, though a slot is free; the third waits. *)
      await "the lone connection's share running and one waiting" (counts 3 1);
      open_gate other;
      List.iter Domain.join competing;
      await "the waiting operation admitted once its connection is alone" (counts 3 0);
      open_gate later;
      List.iter Domain.join again;
      check "every operation ended" (counts 0 0 ()));
  run "an attached connection idle for two minutes no longer halves another's share" (fun () ->
      let now = ref 0. in
      let scheduler = Research_scheduler.create ~clock:(fun () -> !now) ~grace:1. ~capacity:4 () in
      let share owner = List.assoc "connectionCapacity" (Research_scheduler.status scheduler ~owner) in
      Research_scheduler.attach scheduler owner_two;
      check "a connection that has just attached competes" (share owner_one = J.integer 2);
      now := 119.;
      check "and still does just under two minutes later" (share owner_one = J.integer 2);
      now := 120.;
      check "but not once it has been idle for two minutes" (share owner_one = J.integer 4);
      Research_scheduler.run scheduler ~owner:owner_two ~tool:"probe" ~steps:1 ~seconds:5
        ~cancelled:(fun () -> false) ~discard:ignore (fun _ -> now := 200.);
      check "an operation that ended makes it compete again" (share owner_one = J.integer 2);
      now := 320.;
      check "until it has been idle for two minutes since" (share owner_one = J.integer 4);
      Research_scheduler.detach scheduler owner_two);
  run "a call that would wait beyond its limit is refused at once, and a job waits its turn" (fun () ->
      (* On a clock that stands still, a running operation has run no time
         at all, so every estimate below is exact however loaded the
         machine. *)
      let scheduler = Research_scheduler.create ~clock:(fun () -> 0.) ~grace:1. ~capacity:1 () in
      let operation ?job ?(cancelled = fun () -> false) ~tool ~seconds gate =
        Research_scheduler.run ?job scheduler ~owner:owner_one ~tool ~steps:1 ~seconds ~cancelled ~discard:ignore
          (fun _ -> pass gate) in
      let load () = Research_scheduler.load scheduler ~owner:owner_one in
      let refusal action = match action () with
        | () -> None
        | exception Tool_failure.Failed failure when failure.code = Capacity_saturated && failure.retryable ->
            failure.retry_after in
      (* The one place is taken by an operation of a tool none of whose
         operations has ended: it is taken to run a call's default limit. *)
      let held = gate () in
      let unknown = Domain.spawn (fun () -> operation ~tool:"unknown" ~seconds:600 held) in
      await "the operation of unknown length running" (fun () -> (load ()).active = 1);
      let default = float_of_int Research_budget.default_seconds in
      check_eq "a tool without history is taken to run its prior" ~show:string_of_float default
        (load ()).estimated_wait;
      (* Waiting 60 s and then typically running 60 s exceeds 100 s, though
         the wait alone does not: it may retry once the wait leaves it 60 s. *)
      (match refusal (fun () -> operation ~tool:"unknown" ~seconds:100 held) with
       | Some seconds -> check_eq "it may retry in 20 s" ~show:string_of_int 20 seconds
       | None -> check "a call whose wait and run exceed its limit is refused" false);
      check "the refused operation left the queue" ((load ()).queued = 0);
      let stop = Atomic.make false in
      let hopeful = Domain.spawn (fun () -> match operation ~cancelled:(fun () -> Atomic.get stop)
                                                 ~tool:"unknown" ~seconds:600 held with
        | () -> Tool_failure.Code.Diagnostic "admitted" | exception Tool_failure.Failed failure -> failure.code) in
      await "the call whose limit covers its wait queued" (fun () -> (load ()).queued = 1);
      Atomic.set stop true;
      check_eq "it waits for its limit or cancellation instead" ~show:Tool_failure.Code.to_string Research_cancelled (Domain.join hopeful);
      open_gate held;
      Domain.join unknown;
      (* Operations of this tool have run 10000 s, and one has just begun. *)
      Research_scheduler.observe scheduler ~tool:"slow" ~seconds:10_000.;
      let held = gate () in
      let slow = Domain.spawn (fun () -> operation ~tool:"slow" ~seconds:20_000 held) in
      await "the slow operation running" (fun () -> (load ()).active = 1);
      check_eq "a new operation would wait for what the running one has left" ~show:string_of_float 10_000.
        (load ()).estimated_wait;
      (match refusal (fun () -> operation ~tool:"quick" ~seconds:60 held) with
       | Some seconds -> check_eq "it may be retried once a place would be free" ~show:string_of_int 10_000 seconds
       | None -> check "an operation that cannot be admitted in time is refused" false);
      let stop = Atomic.make false in
      let cancelled () = Atomic.get stop in
      let call = Domain.spawn (fun () ->
          match operation ~cancelled ~tool:"quick" ~seconds:20_000 held with
          | () -> Tool_failure.Code.Diagnostic "admitted" | exception Tool_failure.Failed failure -> failure.code) in
      let job = Research_scheduler.start_job scheduler (fun job ->
          of_outcome (fun () -> operation ~job ~cancelled ~tool:"quick" ~seconds:60 held)) in
      await "a call whose limit covers the wait, and a job, both queued" (fun () -> (load ()).queued = 2);
      check_eq "the job's poll says it is queued" ~show:(fun value -> J.encode value) (J.String "queued")
        (J.member "state" (Research_scheduler.job_status "test" job));
      Atomic.set stop true;
      check_eq "the call waited its turn until cancelled" ~show:Tool_failure.Code.to_string Research_cancelled (Domain.join call);
      let status = finished job in
      check "and so did the job"
        (field "status" status = Some (J.String "cancelled") && failure_code status = Some (J.String "research.cancelled"));
      open_gate held;
      Domain.join slow);

  run "a queued job keeps its whole limit once admitted" (fun () ->
      (* The scheduler's clock moves only when the test moves it, so that
         the job waits far longer than its limit without the test waiting
         at all, and no stall of the machine can spend its limit. *)
      let now = Atomic.make 0. in
      let scheduler = Research_scheduler.create ~clock:(fun () -> Atomic.get now) ~grace:1. ~capacity:1 () in
      let held = gate () and entered = Atomic.make false in
      let blocker = Domain.spawn (fun () ->
          Research_scheduler.run scheduler ~owner:owner_one ~tool:"probe" ~steps:1 ~seconds:600 ~cancelled:(fun () -> false)
            ~discard:ignore (fun _ -> Atomic.set entered true; pass held)) in
      await "the place taken" (fun () -> Atomic.get entered);
      let job = Research_scheduler.start_job scheduler (fun job ->
          match Research_scheduler.run ~job scheduler ~owner:owner_one ~tool:"probe" ~steps:1 ~seconds:600
                  ~cancelled:(fun () -> false) ~discard:ignore (fun attempt -> Research_scheduler.stopping attempt) with
          | stopping -> Ok (J.String (if stopping then "told to stop at once" else "ran"))
          | exception Tool_failure.Failed failure -> Error failure) in
      await "the job queued" (fun () -> (Research_scheduler.load scheduler ~owner:owner_one).queued = 1);
      let status = Research_scheduler.job_status "test" job in
      check "a queued job's poll says so, and has no admission yet"
        (field "status" status = Some (J.String "running") && field "state" status = Some (J.String "queued")
         && field "admittedSeconds" status = None && Option.is_some (field "queuedSeconds" status));
      check_eq "its progress says what it waits for" ~show:(fun value -> J.encode value)
        (J.Object ["activity", J.String "queued"; "for", J.String "an operation place"]) (J.member "progress" status);
      (* The job waits longer than its limit for a place. *)
      Atomic.set now 1000.;
      check "a job is not timed out while it waits its turn" ((Research_scheduler.load scheduler ~owner:owner_one).queued = 1);
      check_eq "its poll counts the wait" ~show:(fun value -> J.encode value) (J.integer 1000)
        (Option.value ~default:J.Null (field "queuedSeconds" (Research_scheduler.job_status "test" job)));
      open_gate held;
      Domain.join blocker;
      check_eq "once admitted it has its whole limit to run" ~show:(fun value -> J.encode value) (J.String "ran")
        (J.member "result" (finished job)));

  run "a job's polls follow its admission, stop and abandonment, and keep the failure it reached" (fun () ->
      (* A limit of no seconds passes at once; a long grace keeps the
         attempt stopping until its work returns. *)
      let scheduler = Research_scheduler.create ~grace:600. ~capacity:1 () in
      let seen = ref J.Null in
      let job = Research_scheduler.start_job scheduler (fun job ->
          of_outcome (fun () -> Research_scheduler.run ~job scheduler ~owner:owner_one ~tool:"probe" ~steps:1 ~seconds:0
                        ~cancelled:(fun () -> false) ~discard:ignore (fun attempt ->
                            await "the stop" (fun () -> Research_scheduler.stopping attempt);
                            seen := Research_scheduler.job_status "test" job))) in
      let status = finished job in
      let seconds name = Option.fold ~none:(-1) ~some:J.as_integer (field name !seen) in
      check_eq "an admitted job told to stop is stopping" ~show:(fun value -> J.encode value) (J.String "stopping") (J.member "state" !seen);
      check "its deadline is its admission and its limit, in the time its elapsed seconds count"
        (seconds "admittedSeconds" >= 0 && seconds "limitSeconds" = 0
         && seconds "deadlineSeconds" = seconds "admittedSeconds" + seconds "limitSeconds"
         && seconds "admittedSeconds" <= seconds "elapsedSeconds");
      check "work that stops in its grace completes the job"
        (field "status" status = Some (J.String "completed") && field "state" status = Some (J.String "completed"));
      check "the completed job keeps its operation's times"
        (field "admittedSeconds" status = field "admittedSeconds" !seen
         && field "deadlineSeconds" status = field "deadlineSeconds" !seen && field "waitingFor" status = None);
      (* With no grace, work that ignores its stop is abandoned at once. *)
      let scheduler = Research_scheduler.create ~grace:0. ~capacity:1 () in
      let runaway = gate () and seen = ref [] and ended = Atomic.make false in
      let job = Research_scheduler.start_job scheduler (fun job ->
          of_outcome (fun () -> Research_scheduler.run ~job scheduler ~owner:owner_one ~tool:"probe" ~steps:1 ~seconds:0
                        ~cancelled:(fun () -> false)
                        ~discard:(fun _ -> if !seen = [] then seen := [Research_scheduler.job_status "test" job])
                        (fun _ -> pass runaway; Atomic.set ended true))) in
      let status = finished job in
      check_eq "a job whose operation outlives its grace is abandoned before it fails" ~show:(fun value -> J.encode value)
        (J.String "abandoned") (match !seen with [abandoned] -> J.member "state" abandoned | _ -> J.Null);
      check "it fails as timed out"
        (field "status" status = Some (J.String "failed") && failure_code status = Some (J.String "research.timeout"));
      Research_scheduler.cancel_job job;
      let polled = Research_scheduler.job_status "test" job in
      check "a cancel after it failed leaves the status it reached"
        (field "status" polled = Some (J.String "failed") && field "state" polled = Some (J.String "failed")
         && failure_code polled = Some (J.String "research.timeout")
         && field "cancellationRequested" polled = Some (J.Bool false)
         && field "limitSeconds" polled = Some (J.integer 0));
      open_gate runaway;
      await "the abandoned work ended" (fun () -> Atomic.get ended));

  run "a connection at its share waits for its own operations" (fun () ->
      let scheduler = Research_scheduler.create ~grace:1. ~capacity:4 () in
      Research_scheduler.observe scheduler ~tool:"slow" ~seconds:1_000.;
      Research_scheduler.attach scheduler owner_two;
      let held = gate () in
      let slow = List.init 2 (fun _ -> Domain.spawn (fun () ->
          Research_scheduler.run scheduler ~owner:owner_one ~tool:"slow" ~steps:1 ~seconds:5_000
            ~cancelled:(fun () -> false) ~discard:ignore (fun _ -> pass held))) in
      let load owner = Research_scheduler.load scheduler ~owner in
      await "the connection's share running" (fun () -> (load owner_one).active = 2);
      check "two places are free, but not for the connection at its share"
        ((load owner_one).share = 2 && (load owner_one).estimated_wait > 900. && (load owner_two).estimated_wait = 0.);
      (match Research_scheduler.run scheduler ~owner:owner_one ~tool:"graded_inspect" ~steps:1 ~seconds:300
               ~cancelled:(fun () -> false) ~discard:ignore (fun _ -> ()) with
       | () -> check "a call that would wait for its own operations beyond its limit is refused" false
       | exception Tool_failure.Failed failure ->
           check_eq "it is refused as saturated" ~show:Tool_failure.Code.to_string Capacity_saturated failure.code);
      check_eq "another connection's call is admitted at once" ~show:string_of_int 7
        (Research_scheduler.run scheduler ~owner:owner_two ~tool:"graded_inspect" ~steps:1 ~seconds:5
           ~cancelled:(fun () -> false) ~discard:ignore (fun _ -> 7));
      open_gate held;
      List.iter Domain.join slow;
      Research_scheduler.detach scheduler owner_two);

  run "abandoned operations hold their places until they end" (fun () ->
      let scheduler = Research_scheduler.create ~grace:0. ~capacity:2 () in
      let runaway = gate () and held = gate () and entered = Atomic.make false in
      (match Research_scheduler.run scheduler ~owner:owner_one ~tool:"probe" ~steps:1 ~seconds:0 ~cancelled:(fun () -> false)
               ~discard:ignore (fun _ -> pass runaway) with
       | () -> check "an operation ignoring its stop is abandoned" false
       | exception Tool_failure.Failed failure -> check_eq "it times out" ~show:Tool_failure.Code.to_string Research_timeout failure.code);
      let load owner = Research_scheduler.load scheduler ~owner in
      check "the abandoned operation is no longer active, but still runs"
        ((load owner_one).active = 0 && (load owner_one).abandoned = 1);
      let running = Domain.spawn (fun () ->
          Research_scheduler.run scheduler ~owner:owner_one ~tool:"probe" ~steps:1 ~seconds:600 ~cancelled:(fun () -> false)
            ~discard:ignore (fun _ -> Atomic.set entered true; pass held)) in
      await "a second operation takes the other place" (fun () -> Atomic.get entered);
      let admitted = Atomic.make false in
      let queued = Research_scheduler.start_job scheduler (fun job ->
          of_outcome (fun () -> Research_scheduler.run ~job scheduler ~owner:owner_two ~tool:"probe" ~steps:1 ~seconds:600
                        ~cancelled:(fun () -> false) ~discard:ignore (fun _ -> Atomic.set admitted true))) in
      await "another connection's job queued" (fun () -> (load owner_two).queued = 1);
      let pressure = Research_load.pressure {operations = load owner_two; theories = Graded.Theory_scheduler.usage ()} in
      check "one operation running and one abandoned fill both places"
        ((load owner_two).active = 1 && not (Atomic.get admitted) && pressure <> Research_load.Low
         && pressure <> Research_load.Moderate);
      open_gate runaway;
      await "the place freed by the abandoned operation's end admits the job" (fun () -> Atomic.get admitted);
      check "the job completes" (field "status" (finished queued) = Some (J.String "completed"));
      open_gate held;
      Domain.join running;
      check "every place is free again" ((load owner_one).active = 0 && (load owner_one).abandoned = 0 && (load owner_one).queued = 0));

  run "tool durations persist across schedulers" (fun () ->
      let path = Filename.temp_file "research-durations" ".json" in
      Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
          let first = Research_scheduler.create ~history:path ~grace:1. ~capacity:1 () in
          Research_scheduler.observe first ~tool:"graded_commit" ~seconds:42.;
          let second = Research_scheduler.create ~history:path ~grace:1. ~capacity:1 () in
          check "a new scheduler starts from the durations its predecessor recorded"
            (J.member "graded_commit" (List.assoc "typicalSeconds" (Research_scheduler.status second ~owner:owner_one))
             = J.integer 42);
          Out_channel.with_open_bin path (fun channel -> output_string channel "{not json");
          let third = Research_scheduler.create ~history:path ~grace:1. ~capacity:1 () in
          check "a malformed history is ignored"
            (List.assoc "typicalSeconds" (Research_scheduler.status third ~owner:owner_one) = J.Object [])));

  run "stopping jobs joins every one, whatever another's join raises" (fun () ->
      let scheduler = Research_scheduler.create ~grace:1. ~capacity:1 () in
      let interrupted = Research_scheduler.start_job scheduler (fun _ -> raise Sys.Break) in
      await "the interrupted job finished" (fun () -> not (Research_scheduler.job_running interrupted));
      let started = Atomic.make false and finished = Atomic.make false in
      let lingering = Research_scheduler.start_job scheduler (fun job ->
          Atomic.set started true;
          await "its cancellation" (fun () -> Research_scheduler.job_cancelled job);
          (* It takes a while to wind down once cancelled. *)
          Unix.sleepf 0.2;
          Atomic.set finished true;
          Ok J.Null) in
      await "the lingering job started" (fun () -> Atomic.get started);
      let raised = try Research_scheduler.stop_jobs [interrupted; lingering]; false with Sys.Break -> true in
      check "the interrupt still propagates" raised;
      check "but only once the other job has been joined" (Atomic.get finished));
  run "load names its pressure, and advises only above low" (fun () ->
      let operations = {Research_scheduler.capacity = 8; active = 0; queued = 0; share = 8; own_running = 0; own_queued = 0;
                        own_abandoned = 0; abandoned = 0; waits = []; estimated_wait = 0.} in
      let theories = {Graded.Theory_scheduler.running = 0; assisting = 0; blocked = 0; resuming = 0; queued = 0; awaited = 0; workers = 0; limit = 10; admitting = 10;
                      draining = false; oldest_queued_seconds = 0.} in
      let pressure operations theories = Research_load.pressure {operations; theories} in
      check "an idle server is lightly loaded, and gives no advice"
        (pressure operations theories = Low && Research_load.advice {operations; theories} = []);
      check "operations busy on half the cores is moderate" (pressure {operations with active = 5} theories = Moderate);
      check "half the cores checking is moderate" (pressure operations {theories with running = 5} = Moderate);
      check "a wait for another load's check is moderate"
        (pressure {operations with active = 1; waits = ["the editor's check of Top"]} theories = Moderate);
      check "every place in use is high" (pressure {operations with active = 8} theories = High);
      check "every core checking with more waiting is high" (pressure operations {theories with running = 10; queued = 3} = High);
      check "an operation queued briefly is high" (pressure {operations with active = 8; queued = 1; estimated_wait = 5.} theories = High);
      check "a wait as long as a call's default limit is saturated"
        (pressure {operations with active = 8; queued = 1; estimated_wait = 60.} theories = Saturated);
      check "as many queued as there are places is saturated" (pressure {operations with active = 8; queued = 8} theories = Saturated);
      check "abandoned operations at the server's tolerance are saturated"
        (pressure {operations with abandoned = Graded.Domain_budget.abandoned} theories = Saturated);
      (* The host's memory counts without a configured budget. *)
      let physical = 1 lsl 40 in
      let with_footprint percent action =
        Graded.Runtime_memory.install_host ~physical_bytes:physical ~footprint:(fun () -> physical / 100 * percent) ~available:(fun () -> 0);
        Fun.protect ~finally:(fun () -> Graded.Runtime_memory.install_host ~physical_bytes:0 ~footprint:(fun () -> 0) ~available:(fun () -> 0))
          action in
      with_footprint 50 (fun () ->
          check "a footprint of half the host's memory is moderate" (pressure operations theories = Moderate);
          check "the advice gives the footprint's share of the host"
            (List.exists (fun sentence -> contains sentence "footprint is 50% of the host's memory")
               (Research_load.advice {operations; theories})));
      with_footprint 80 (fun () ->
          check "a footprint near exhausting the host is high" (pressure operations theories = High));
      Graded.Runtime_memory.install_host ~physical_bytes:physical ~footprint:(fun () -> physical / 10)
        ~available:(fun () -> physical / 100 * 15);
      Fun.protect ~finally:(fun () -> Graded.Runtime_memory.install_host ~physical_bytes:0 ~footprint:(fun () -> 0) ~available:(fun () -> 0))
        (fun () ->
           let held = {theories with queued = 3; running = 1; admitting = 1} in
           check "a host short of available memory is high, and the advice for checks held back says so"
             (pressure operations theories = High
              && List.exists (fun sentence -> contains sentence "(the host has 15% of its memory available, below 20%")
                (Research_load.advice {operations; theories = held})));
      check "without a host's measurements the idle server is lightly loaded again" (pressure operations theories = Low);
      let busy = {Research_load.operations = {operations with active = 8; queued = 3; own_queued = 2; estimated_wait = 42.;
                                                             waits = ["the editor's check of Top"; "the editor's check of Top"]};
                  theories = {theories with running = 10; queued = 4}} in
      let advice = Research_load.advice busy in
      List.iter (fun fragment ->
          check ("the advice says: " ^ fragment) (List.exists (fun sentence -> contains sentence fragment) advice))
        ["3 operations wait for the 8 operation places, 2 of them this connection's"; "about 42 s";
         "All 10 cores are checking theories and 4 more checks wait";
         "2 operations are waiting for the editor's check of Top"];
      let member name load = J.member_opt name (Research_load.to_json load) in
      check "the busy server's load is high, with its advice"
        (member "pressure" busy = Some (J.String "high") && member "estimatedWaitSeconds" busy = Some (J.integer 42)
         && Option.is_some (member "advice" busy));
      check "the idle server's load has no advice" (member "advice" {operations; theories} = None));

  run "load counts abandoned operations and theory checks as busy domains" (fun () ->
      let operations = {Research_scheduler.capacity = 8; active = 0; queued = 0; share = 8; own_running = 0; own_queued = 0;
                        own_abandoned = 0; abandoned = 0; waits = []; estimated_wait = 0.} in
      let theories = {Graded.Theory_scheduler.running = 0; assisting = 0; blocked = 0; resuming = 0; queued = 0; awaited = 0; workers = 0; limit = 10; admitting = 10;
                      draining = false; oldest_queued_seconds = 0.} in
      let load operations theories = {Research_load.operations; theories} in
      let pressure operations theories = Research_load.pressure (load operations theories) in
      check "an abandoned operation still running is at least moderate"
        (pressure {operations with abandoned = 1} theories = Moderate);
      let advice = Research_load.advice (load {operations with abandoned = 1; own_abandoned = 1} theories) in
      check "and the advice says it holds a place"
        (List.exists (fun sentence -> contains sentence "1 abandoned operation still runs"
                                      && contains sentence "1 of them this connection's") advice);
      let mixed = load {operations with active = 3} {theories with running = 3} in
      check "operations and theory checks together on half the cores are moderate"
        (Research_load.busy mixed = 6 && Research_load.pressure mixed = Moderate
         && J.member_opt "busyDomains" (Research_load.to_json mixed) = Some (J.integer 6));
      check "operations, abandoned ones and theory checks on every core are high"
        (pressure {operations with active = 4; abandoned = 2} {theories with running = 4} = High);
      check "running and abandoned operations filling every place are high"
        (pressure {operations with active = 6; abandoned = 2} theories = High);
      check "twice as many busy domains as cores are saturated"
        (pressure {operations with active = 8; abandoned = 2} {theories with running = 10} = Saturated);
      check "abandoned operations at the server's tolerance are saturated"
        (pressure {operations with abandoned = Graded.Domain_budget.abandoned} theories = Saturated);
      let advice = Research_load.advice (load {operations with active = 3; abandoned = 1} {theories with running = 2}) in
      check "the advice counts every busy domain"
        (List.exists (fun sentence -> contains sentence "6 domains are busy for 10 cores (3 operations running, 1 abandoned, 2 theories checking)") advice);
      let discovering = load operations {theories with running = 1; assisting = 4} in
      check "workers discovering theories are busy, but are not counted checking"
        (Research_load.busy discovering = 5 && Research_load.pressure discovering = Moderate
         && J.member_opt "theoriesChecking" (Research_load.to_json discovering) = Some (J.integer 1)
         && J.member_opt "theoriesDiscovering" (Research_load.to_json discovering) = Some (J.integer 4));
      check "and the advice names them"
        (List.exists (fun sentence -> contains sentence "1 theories checking, 4 workers discovering theories)")
           (Research_load.advice discovering)));
  run "load tells checks held back by memory from checks without a free worker" (fun () ->
      (* Workers spawned stay for the process's life: a pool that once
         spawned every worker it may has them all still, idle or not. *)
      let operations = {Research_scheduler.capacity = 8; active = 0; queued = 0; share = 8; own_running = 0; own_queued = 0;
                        own_abandoned = 0; abandoned = 0; waits = []; estimated_wait = 0.} in
      let workers = Graded.Domain_budget.theory_workers in
      let theories = {Graded.Theory_scheduler.running = 1; assisting = 0; blocked = 0; resuming = 0; queued = 12; awaited = 12;
                      workers; limit = 10; admitting = 10; draining = false; oldest_queued_seconds = 0.} in
      let advice theories = Research_load.advice {operations; theories} in
      let says fragment theories = List.exists (fun sentence -> contains sentence fragment) (advice theories) in
      let held = {theories with admitting = 1; oldest_queued_seconds = 41.5} in
      check "checks held back by memory pressure are high pressure, and the advice says why and for how long"
        (Research_load.pressure {operations; theories = held} = High
         && says "12 checks wait while memory is pressured" held && says ", the longest for 42 s:" held
         && J.member_opt "oldestQueuedSeconds" (Research_load.to_json {operations; theories = held}) = Some (J.integer 42)
         && not (says "workers are taken" held));
      (* Physical memory of one byte: any live data a collection confirms
         implies a footprint beyond it. *)
      Graded.Runtime_memory.install_host ~physical_bytes:1 ~footprint:(fun () -> 0) ~available:(fun () -> 0);
      Fun.protect ~finally:(fun () -> Graded.Runtime_memory.install_host ~physical_bytes:0 ~footprint:(fun () -> 0) ~available:(fun () -> 0))
        (fun () ->
           Graded.Runtime_memory.reclaim ();
           check "the advice gives the live data a full collection confirmed, and the threshold it passed"
             (says "while memory is pressured (live data of" held
              && says "as a full collection confirmed, implies a footprint of" held && says "beyond 70%" held));
      let drained = {held with admitting = 0; draining = true} in
      check "checks held back by a drain say the server drains to compact, and that it is no stall"
        (Research_load.pressure {operations; theories = drained} = High
         && says "12 checks wait while the server drains to compact its heap, the longest for 42 s" drained
         && says "until the 1 check under way finishes and the heap is compacted" drained
         && says "This is not a stall" drained && not (says "while memory is pressured" drained)
         && J.member_opt "theoriesDraining" (Research_load.to_json {operations; theories = drained}) = Some (J.Bool true));
      check "once the checks under way have finished, the drain waits for requests computing"
        (says "until no request is computing" {drained with running = 0});
      check "idle workers are not taken, whatever the number spawned" (not (says "workers are taken" theories));
      let taken = {theories with blocked = workers - 2; resuming = 1} in
      check "workers all running or waiting for other checks are taken, and the advice counts those waiting"
        (Research_load.pressure {operations; theories = taken} = High
         && says (Printf.sprintf "12 checks wait for a theory worker although only 1 of the 10 cores are checking: \
                                  all %d workers are taken, %d by checks waiting" workers (workers - 1)) taken
         && not (says "memory budget" taken)));
  run "a timeout names the wait that took longest, and what it still waits for" (fun () ->
      let scheduler = Research_scheduler.create ~grace:1. ~capacity:1 () in
      let timeout work = match Research_scheduler.run scheduler ~owner:owner_one ~tool:"probe" ~steps:1 ~seconds:1
                                   ~cancelled:(fun () -> false) ~discard:ignore (fun attempt ->
                                       work attempt;
                                       await "the limit" (fun () -> Research_scheduler.stopping attempt);
                                       raise Graded.Search_control.Cancelled) with
        | () -> "no timeout"
        | exception Tool_failure.Failed failure -> failure.error in
      (* A long wait on another request's check, then a brief one for a
         processor that has ended: the last wait begun is not what the
         operation spent its time on. *)
      let message = timeout (fun attempt ->
          Research_scheduler.waiting_for attempt ~key:"A" Research_scheduler.Work "the editor's check of A";
          Unix.sleepf 0.3;
          Research_scheduler.stopped_waiting attempt ~key:"A";
          Research_scheduler.waiting_for attempt ~key:"B" Research_scheduler.Processor "a free processor to check B";
          Research_scheduler.stopped_waiting attempt ~key:"B") in
      check ("the message names the longest wait: " ^ message) (contains message "for the editor's check of A");
      check ("and does not blame the processor: " ^ message)
        (not (contains message "a free processor to check B") && not (contains message "now waiting"));
      (* Waits under way when the limit passes are named, however many. *)
      let message = timeout (fun attempt ->
          List.iter (fun name ->
              Research_scheduler.waiting_for attempt ~key:name Research_scheduler.Processor ("a free processor to check " ^ name))
            ["C"; "D"; "E"; "F"]) in
      check ("the waits under way are named: " ^ message)
        (contains message "now waiting for" && contains message "and 1 more");
      (* Overlapping waits block the operation once, not twice. *)
      let message = timeout (fun attempt ->
          Research_scheduler.waiting_for attempt ~key:"G" Research_scheduler.Work "the editor's check of G";
          Research_scheduler.waiting_for attempt ~key:"H" Research_scheduler.Work "the editor's check of H";
          Unix.sleepf 0.2;
          Research_scheduler.stopped_waiting attempt ~key:"G";
          Research_scheduler.stopped_waiting attempt ~key:"H") in
      check ("two waits at once are one blocked interval: " ^ message)
        (contains message "s blocked on other work" && not (contains message "0.4 s blocked"));
      (* An operation whose theories only queued for a processor is told
         so, with the theory that queued longest, and not that other work
         blocked it. *)
      let message = timeout (fun attempt ->
          Research_scheduler.waiting_for attempt ~key:"P" Research_scheduler.Processor "a free processor to check P";
          Unix.sleepf 0.1;
          Research_scheduler.waiting_for attempt ~key:"Q" Research_scheduler.Processor "a free processor to check Q";
          Unix.sleepf 0.2;
          Research_scheduler.stopped_waiting attempt ~key:"Q") in
      check ("the time queued is named apart, with the theory that waited longest: " ^ message)
        (contains message "s with checks queued for a processor, the longest wait"
         && contains message "for a free processor to check P;"
         && contains message "now waiting for a free processor to check P"
         && not (contains message "blocked on other work"));
      (* Queued and blocked at once, each kind is told with its own longest wait. *)
      let message = timeout (fun attempt ->
          Research_scheduler.waiting_for attempt ~key:"R" Research_scheduler.Processor "a free processor to check R";
          Research_scheduler.waiting_for attempt ~key:"" Research_scheduler.Work "the theory lock, held by another";
          Unix.sleepf 0.2;
          Research_scheduler.stopped_waiting attempt ~key:"") in
      check ("each kind of wait is told apart: " ^ message)
        (contains message "for a free processor to check R" && contains message "s blocked on other work, the longest wait"
         && contains message "for the theory lock, held by another"));
  run "waiting for a job ends with it, its cancellation or its time, and keeps no descriptor" (fun () ->
      let scheduler = Research_scheduler.create ~grace:1. ~capacity:1 () in
      let held = gate () in
      let job = Research_scheduler.start_job scheduler (fun _ -> pass held; Ok J.Null) in
      let before = descriptors () in
      let asked = ref 0 in
      Research_scheduler.await_job job ~seconds:patience ~cancelled:(fun () -> incr asked; !asked > 2);
      check "a cancelled wait returns while the job runs" (Research_scheduler.job_running job);
      Research_scheduler.await_job job ~seconds:0. ~cancelled:(fun () -> false);
      check "so does one whose time has passed" (Research_scheduler.job_running job);
      let waiter = Domain.spawn (fun () -> Research_scheduler.await_job job ~seconds:patience ~cancelled:(fun () -> false)) in
      open_gate held;
      Domain.join waiter;
      check "a wait for the whole job returns once it has finished" (not (Research_scheduler.job_running job));
      Research_scheduler.join_job job;
      check_eq "no wait keeps a descriptor" ~show:string_of_int before (descriptors ()));

  run "an operation's progress is read outside the scheduler's lock" (fun () ->
      let scheduler = Research_scheduler.create ~grace:1. ~capacity:1 () in
      let reported = gate () and done_ = gate () in
      let operation = Domain.spawn (fun () ->
          run_operation scheduler (fun attempt ->
              (* A report that consults the scheduler, as a large one may
                 take its time. *)
              Research_scheduler.set_progress attempt (fun () ->
                  J.integer (Research_scheduler.load scheduler ~owner:owner_one).active);
              Research_scheduler.waiting_for attempt ~key:"A" Research_scheduler.Work "the editor's check of A";
              open_gate reported;
              pass done_)) in
      pass reported;
      let status = J.Object (Research_scheduler.status scheduler ~owner:owner_one) in
      open_gate done_;
      Domain.join operation;
      match J.member "operations" status with
      | J.Array [operation] ->
          check_eq "the report sees the scheduler" ~show:(fun value -> J.encode value) (J.integer 1) (J.member "progress" operation);
          check_eq "with what it waits for" ~show:(fun value -> J.encode value) (J.Array [J.String "the editor's check of A"])
            (J.member "waitingFor" operation)
      | other -> check_eq "one operation" ~show:(fun value -> J.encode value) J.Null other);

  run "progress says how far discovery has read until the closure is known" (fun () ->
      let progress = Research_progress.create () in
      Research_progress.record progress (Discovering {read = 40; found = 90; latest = Graded.Theory_name.of_string "Sets.Basic"});
      let json = Research_progress.json progress in
      check "the operation is discovering" (J.member_opt "activity" json = Some (J.String "discovering"));
      check "with how many theories are read of those found, and the latest"
        (J.member_opt "discovery" json
         = Some (J.Object ["read", J.integer 40; "found", J.integer 90; "latest", J.String "Sets.Basic"]));
      check "the sentence says so"
        (match Research_progress.text progress with
         | Some text -> contains text "discovering imports: 40 of the 90 theories found so far read, Sets.Basic last"
         | None -> false);
      Research_progress.record progress (Closure 120);
      let json = Research_progress.json progress in
      check "once the closure is known, discovery is over"
        (J.member_opt "discovery" json = None && J.member_opt "activity" json = Some (J.String "checked")));
  run "progress keeps every theory under way, not the latest event" (fun () ->
      let name = Graded.Theory_name.of_string in
      let progress = Research_progress.create () in
      check "nothing is reported before anything happens"
        (Research_progress.json progress = J.Null && Research_progress.text progress = None);
      List.iter (Research_progress.record progress)
        [Queued (name "Slow"); Checking (name "Slow"); Commands (name "Slow", 25, None);
         Queued (name "Held"); Checking (name "Held"); Awaiting (name "Held", "another request");
         Queued (name "Next")];
      let theories () = match J.member_opt "theories" (Research_progress.json progress) with
        | Some theories -> List.map (fun theory ->
            let field key = Option.map J.as_string (J.member_opt key theory) in
            Option.get (field "theory"), Option.get (field "state")) (J.as_array theories)
        | None -> [] in
      let activity () = Option.map J.as_string (J.member_opt "activity" (Research_progress.json progress)) in
      let show_states states = String.concat ", " (List.map (fun (theory, state) -> theory ^ " " ^ state) states) in
      check_eq "each theory has a state of its own, those on a processor first"
        ~show:show_states
        ["Slow", "checking"; "Held", "awaiting"; "Next", "queued"] (theories ());
      (* Publication follows canonical order, and another theory's
         command count arrives: neither replaces the theories still under way. *)
      let text = "theory Slow where\nlemma hard: shows p \xe2\x87\x92 p\n  by iprover\n" in
      let source = Graded.Source.make ~uri:"file:///Slow.grd" ~version:0 text in
      let lemma = Graded.Source.range source 18 (String.length text) in
      List.iter (Research_progress.record progress) [Checked (name "Earlier"); Commands (name "Slow", 50, Some lemma)];
      check_eq "a later event of another theory leaves the rest in place"
        ~show:show_states
        ["Slow", "checking"; "Held", "awaiting"; "Next", "queued"] (theories ());
      let slow = List.find (fun theory -> J.member_opt "theory" theory = Some (J.String "Slow"))
          (J.as_array (Option.get (J.member_opt "theories" (Research_progress.json progress)))) in
      check "the command count and how long the theory has been quiet are reported"
        (J.member_opt "commands" slow = Some (J.integer 50) && J.member_opt "quietSeconds" slow <> None);
      check "and so are the line and heading of the command now running"
        (J.member_opt "line" slow = Some (J.integer 1) && J.member_opt "command" slow = Some (J.String "lemma hard: shows p \xe2\x87\x92 p"));
      let held = List.find (fun theory -> J.member_opt "theory" theory = Some (J.String "Held"))
          (J.as_array (Option.get (J.member_opt "theories" (Research_progress.json progress)))) in
      check "an awaited check names whose it is"
        (J.member_opt "holder" held = Some (J.String "another request")
         && J.member_opt "for" held = Some (J.String "another request's check of Held"));
      check_eq "a theory on a processor makes the operation checking" ~show:Fun.id "checking" (Option.get (activity ()));
      check "the sentence names what runs and what waits"
        (match Research_progress.text progress with
         | Some text -> contains text "checking Slow (50 commands" && contains text "another request's check of Held"
                        && contains text "a free processor to check Next" && contains text "1 theories checked"
         | None -> false);
      Research_progress.record progress (Finished (name "Slow"));
      check_eq "a theory that finished is no longer under way" ~show:show_states
        ["Held", "awaiting"; "Next", "queued"] (theories ());
      check_eq "with none on a processor the operation waits" ~show:Fun.id "waiting" (Option.get (activity ()));
      List.iter (Research_progress.record progress) [Finished (name "Held"); Finished (name "Next")];
      check_eq "with none under way the load has checked what it did" ~show:Fun.id "checked" (Option.get (activity ()));
      Research_progress.record progress (Waiting "the editor's snapshot");
      check "a wait for the lock is reported with its holder"
        (activity () = Some "waiting"
         && Option.bind (J.member_opt "lock" (Research_progress.json progress)) (J.member_opt "holder")
            = Some (J.String "the editor's snapshot"));
      Research_progress.record progress (Acquired 1.);
      check_eq "and ends when the lock is acquired" ~show:Fun.id "checked" (Option.get (activity ())));
  run "progress reports what a check warned about, a misread name first, while the theory is checked" (fun () ->
      let name = Graded.Theory_name.of_string in
      let text = "theory Slow where\nlemma hard: shows distinct xs\n  by blast\n" in
      let source = Graded.Source.make ~uri:"file:///Slow.grd" ~version:0 text in
      let lemma = Graded.Source.range source 18 (String.length text) in
      let at word = let start = Option.get (Graded.Text.find text word) in
        Graded.Source.range source start (start + String.length word) in
      let fallback = Graded.Diagnostic.warning ~code:Proof_fallback ~phase:Proof (at "blast") "a slower route was taken" in
      let misread = Graded.Diagnostic.warning ~code:Term_hidden_constant ~phase:Elaboration (at "distinct")
          "“distinct” is bound as a variable here; Data.List.Distinct declares a constant “distinct”: import it to use the constant" in
      let progress = Research_progress.create () in
      List.iter (Research_progress.record progress)
        [Checking (name "Slow"); Commands (name "Slow", 1, Some lemma); Warned (name "Slow", fallback);
         Warned (name "Slow", misread); Warned (name "Slow", misread)];
      let codes () =
        let slow = List.find (fun theory -> J.member_opt "theory" theory = Some (J.String "Slow"))
            (J.as_array (Option.get (J.member_opt "theories" (Research_progress.json progress)))) in
        Option.value ~default:"" (Option.map J.as_string (J.member_opt "state" slow)),
        (match J.member_opt "warnings" slow with
         | Some warnings -> List.map (fun warning -> J.as_string (J.member "code" warning)) (J.as_array warnings)
         | None -> []) in
      check_eq "each warning once, the misread name first" ~show:(fun (state, codes) -> state ^ ": " ^ String.concat ", " codes)
        ("checking", ["term.hidden_constant"; "proof.fallback"]) (codes ());
      check "the sentence gives the misread name"
        (match Research_progress.text progress with
         | Some text -> contains text "Slow warned:" && contains text "“distinct” is bound as a variable here"
         | None -> false);
      (* A theory whose check failed is surveyed past its failures, its
         proofs still searching: what it warned about stays reported. *)
      Research_progress.record progress (Surveying (name "Slow", 1, Some lemma));
      check_eq "the warnings stay while the theory is surveyed" ~show:(fun (state, codes) -> state ^ ": " ^ String.concat ", " codes)
        ("surveying", ["term.hidden_constant"; "proof.fallback"]) (codes ());
      Research_progress.record progress (Warned (name "Slow", fallback));
      check_eq "and a later warning leaves it surveyed" ~show:(fun (state, codes) -> state ^ ": " ^ String.concat ", " codes)
        ("surveying", ["term.hidden_constant"; "proof.fallback"]) (codes ());
      (* A misread name found after many other warnings is still reported. *)
      let other index = Graded.Diagnostic.warning ~code:Proof_fallback ~phase:Proof (at "blast")
          (Printf.sprintf "a slower route was taken, %d" index) in
      let late = Graded.Diagnostic.warning ~code:Term_hidden_constant ~phase:Elaboration (at "xs")
          "“xs” is bound as a variable here" in
      List.iter (Research_progress.record progress)
        (List.init 6 (fun index -> Graded.Theory_loader.Warned (name "Slow", other index)) @ [Warned (name "Slow", late)]);
      check_eq "a late misread name displaces another kind of warning" ~show:(fun (_, codes) -> String.concat ", " codes)
        ("surveying", ["term.hidden_constant"; "term.hidden_constant"; "proof.fallback"; "proof.fallback"; "proof.fallback"])
        (codes ()));
  finish ()
