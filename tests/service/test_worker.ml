(** Exercise the production process manager against a separate OCaml runtime. *)
open Graded
open Graded_wire
open Graded_host
open Check

let with_worker arguments action =
  let process = Worker_process.start ~program:(built "workers/worker_probe.exe") ~arguments in
  Fun.protect ~finally:(fun () -> Worker_process.close process) (fun () -> action process)

(* The worker transport's refusal, or what happened instead. *)
let refusal action =
  match action () with
  | _ -> "no failure"
  | exception Worker_process.Error message -> message

let () =
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
  run "isolated OCaml worker reconstructs a host theorem" (fun () ->
      let bootstrap = Bootstrap.create () in
      let theory = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class ~tuple:bootstrap.tuple bootstrap.state ~name:(Theory_name.of_string "WorkerTest") in
      let service = Kernel_service.create theory in
      with_worker [] (fun process ->
          let deadline = patient_deadline () in
          let rec serve () =
            let message = Worker_process.receive ~deadline process in
            match List.assoc_opt "complete" (Json.as_object message) with
            | Some reference -> Kernel_rpc.reference.decode reference
            | None ->
                Worker_process.send ~deadline process (Kernel_rpc.handle service message);
                serve () in
          let reference = serve () in
          let theorem = match Kernel_service.theorem service reference with
            | Ok theorem -> theorem
            | Error error -> failwith error.message in
          let goal = Tactics.mk_goal ~bound:World.choice (Syntax.make_equation (Syntax.truth_term, Syntax.truth_term)) in
          let result = Proof_state.start (Theory.signature theory) goal
              |> Proof_state.apply (Tactics.accept_tac theorem) |> Proof_state.theorem in
          check "host kernel theorem" (Kernel.grade result = World.intuitionistic && Kernel.hypotheses result = []);
          check "user stdout does not corrupt RPC"
            (Worker_process.log process = "ordinary worker output\n")));

  run "worker timeout and cancellation terminate the process" (fun () ->
      with_worker ["hang"] (fun process ->
          check_eq "deadline enforced" ~show:Fun.id "the worker did not respond in time" (refusal (fun () ->
              Worker_process.receive ~deadline:(Deadline.after 0.1) process));
          check_eq "timed out process closed" ~show:Fun.id "the worker has already stopped" (refusal (fun () ->
              Worker_process.receive ~deadline:(patient_deadline ()) process)));
      with_worker ["hang"] (fun process ->
          let cancelled = match Worker_process.receive ~cancelled:(fun () -> true)
              ~deadline:(patient_deadline ()) process with
            | _ -> false
            | exception Worker_process.Cancelled -> true in
          check "cancellation preserved" cancelled));

  run "a worker that closed its input is an error, not a signal" (fun () ->
      with_worker ["close_input"] (fun process ->
          let deadline = patient_deadline () in
          let failure = match
              for _ = 1 to 64 do Worker_process.send ~deadline process (Json.String (String.make 65536 'x')) done with
            | () -> "no failure"
            | exception Worker_process.Error message -> message in
          check_eq "closed input reported" ~show:Fun.id "worker closed its input before reading a message" failure));

  run "a worker refuses a kernel reply of the wrong shape" (fun () ->
      let requests, request_end = Unix.pipe ~cloexec:true () and replies, reply_end = Unix.pipe ~cloexec:true () in
      let connection = Graded_worker.Connection.create ~input:(Unix.in_channel_of_descr replies)
          ~output:(Unix.out_channel_of_descr request_end) in
      Fun.protect ~finally:(fun () ->
          Graded_worker.Connection.close connection;
          List.iter (fun descriptor -> try Unix.close descriptor with Unix.Unix_error _ -> ()) [requests; reply_end])
        (fun () ->
          let reply = Framing.encode (Json.encode (Json.Object [
              "version", Json.integer 1; "id", Json.integer 0; "result", Json.Array [Json.String "a kind"]])) in
          ignore (Unix.write_substring reply_end reply 0 (String.length reply));
          check_eq "the malformed result is a connection error" ~show:Fun.id
            "malformed kernel reply: result[0]: expected one of type, term, theorem"
            (match Graded_worker.Connection.call connection (Kernel_rpc.Kinds []) with
             | _ -> "no failure"
             | exception Graded_worker.Connection.Error message -> message)));

  run "a failed start releases its descriptors" (fun () ->
      let lowest () =
        let descriptor = Unix.openfile "/dev/null" [Unix.O_RDONLY; Unix.O_CLOEXEC] 0 in
        Unix.close descriptor;
        descriptor in
      let before = lowest () in
      for attempt = 1 to 100 do
        check_eq (Printf.sprintf "missing program rejected on attempt %d" attempt) ~show:Fun.id
          "the worker could not be started: no such file or directory" (refusal (fun () ->
              Worker_process.close (Worker_process.start ~program:(built "workers/missing.exe") ~arguments:[])))
      done;
      check "no descriptor leaked" (lowest () = before));

  run "a worker's programs read no protocol input and end with it" (fun () ->
      let process = Worker_process.start ~program:(built "workers/worker_probe.exe") ~arguments:["descendant"] in
      let deadline = patient_deadline () in
      let descendant = int_of_string (Json.as_string (Worker_process.receive ~deadline process)) in
      Worker_process.send ~deadline process (Json.String "a protocol frame");
      let rec report () =
        let log = Worker_process.log process in
        if contains log "\n" || Deadline.expired deadline then log
        else (ignore (Worker_process.annotate ~wait:0.05 process ~since:0 ""); report ()) in
      check_eq "the program the worker ran found its input empty" ~show:Fun.id "its input is empty\n" (report ());
      Worker_process.close process;
      let rec ended () =
        match Unix.kill descendant 0 with
        | () -> not (Deadline.expired deadline) && (Unix.sleepf 0.01; ended ())
        | exception Unix.Unix_error (Unix.ESRCH, _, _) -> true in
      check "closing the worker kills the program it ran" (ended ()));

  run "closing waits for a stopping worker and kills a stuck one" (fun () ->
      let process = Worker_process.start ~program:(built "workers/extension_probe.exe") ~arguments:[] in
      let deadline = patient_deadline () in
      ignore (Worker_process.receive ~deadline process);
      Worker_process.send ~deadline process (Extension_protocol.message.encode Stop);
      Worker_process.close ~grace:patience process;
      check "stopped worker exits normally" (Worker_process.status process = Some (Unix.WEXITED 0));
      let process = Worker_process.start ~program:(built "workers/worker_probe.exe") ~arguments:["hang"] in
      let started = Deadline.start () in
      Worker_process.close ~grace:0.2 process;
      let elapsed = Deadline.elapsed started in
      check "stuck worker killed" (Worker_process.status process = Some (Unix.WSIGNALED Sys.sigkill));
      (* The probe never exits by itself, so its end is the kill. *)
      check "after its grace period" (elapsed >= 0.2));

  run "worker transport rejects truncation and bounds diagnostics" (fun () ->
      with_worker ["truncate"] (fun process ->
          check_eq "partial frame rejected" ~show:Fun.id "truncated frame" (refusal (fun () ->
              Worker_process.receive ~deadline:(patient_deadline ()) process)));
      with_worker ["verbose"] (fun process ->
          let deadline = patient_deadline () in
          check "verbose worker completes" (Worker_process.receive ~deadline process = Json.Bool true);
          check "diagnostic output bounded" (String.length (Worker_process.log process) <= 65576);
          check_eq "the final 64 KiB are retained" ~show:string_of_int
            (65536 + String.length "[earlier worker output truncated]\n") (String.length (Worker_process.log process));
          check "diagnostics marked as truncated"
            (String.starts_with ~prefix:"[earlier worker output truncated]" (Worker_process.log process))));
  finish ()
