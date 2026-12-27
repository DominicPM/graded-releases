open Graded_host
open Check

(* Run as [--spin seconds], this executable computes until it has used that
   much processor time and exits: a descendant whose processor time is known
   whatever the speed or load of the machine. *)
let () =
  match Sys.argv with
  | [|_; "--spin"; seconds|] ->
      helper ();
      let seconds = float_of_string seconds in
      while Sys.time () < seconds do ignore (Sys.opaque_identity (ref 0)) done;
      exit 0
  | [|_; "--dispositions"|] ->
      (* Whether SIGPIPE was ignored and SIGUSR1 blocked when it started. *)
      helper ();
      let ignored = Sys.signal Sys.sigpipe Sys.Signal_default = Sys.Signal_ignore in
      let blocked = List.mem Sys.sigusr1 (Unix.sigprocmask Unix.SIG_BLOCK []) in
      print_string (Printf.sprintf "ignored=%b blocked=%b" ignored blocked);
      exit 0
  | _ -> ()

let execute ?max_output ?cancelled ?(seconds = patience) script =
  Process_run.run_recorded ?max_output ?cancelled ~limit:(Process_run.elapsed (Deadline.after seconds))
    ~description:"recorded child" ~program:"/bin/sh" ~arguments:["-c"; script] ()

let reaped pid =
  try ignore (Unix.waitpid [Unix.WNOHANG] pid); false
  with Unix.Unix_error (Unix.ECHILD, _, _) -> true

let with_pid action =
  let path = Filename.temp_file "graded-recorded-process-" ".pid" in
  Sys.remove path;
  Fun.protect ~finally:(fun () -> if Sys.file_exists path then Sys.remove path) (fun () -> action path)

let () =
  run "recorded completion keeps exact bytes at the output bound" (fun () ->
      match execute ~max_output:5 "printf 'a\\377bcd'" with
      | Ok result -> check "a complete output equal to the cap is accepted"
          (result.status = Unix.WEXITED 0 && result.output = "a\255bcd")
      | Error _ -> check "child completed" false);
  run "recorded overflow retains exactly the bounded raw prefix" (fun () ->
      match execute ~max_output:17 "printf '\\37701234567890123456789'" with
      | Ok _ -> check "child exceeded the cap" false
      | Error refusal -> check "overflow reason and prefix are retained"
          (refusal.reason = Process_run.Output_limit && refusal.output = String.sub "\25501234567890123456789" 0 17
           && refusal.message = "recorded child exceeded its output limit of 17 bytes"));
  run "recorded timeout retains already captured output and reaps the child" (fun () ->
      match execute ~seconds:1. "printf '%d\\n' $$; printf '\\377started\\n'; exec /bin/sleep 10" with
      | Ok _ -> check "child timed out" false
      | Error refusal ->
          let pid, output = match String.split_on_char '\n' refusal.output with
            | pid :: rest -> int_of_string pid, String.concat "\n" rest | _ -> assert false in
          check "timeout has a raw captured prefix and its own reason"
            (refusal.reason = Process_run.Timeout && refusal.message = "recorded child timed out" && output = "\255started\n");
          check "timeout cleanup already reaped the owned process" (reaped pid));
  run "timeout terminates descendants after the direct child has exited" (fun () ->
      with_pid (fun marker ->
          let result = Process_run.run_recorded ~limit:(Process_run.elapsed (Deadline.after 0.25))
              ~description:"descendant" ~program:"/bin/sh"
              ~arguments:["-c"; "(/bin/sleep 1; printf survived > \"$1\") & exit 0"; "child"; marker] () in
          check "inherited output keeps the run open until timeout"
            (match result with Error refusal -> refusal.reason = Process_run.Timeout | Ok _ -> false);
          Unix.sleepf 1.25;
          check "descendant cannot execute after cleanup" (not (Sys.file_exists marker))));
  run "output overflow terminates the whole child group" (fun () ->
      with_pid (fun marker ->
          let result = Process_run.run_recorded ~max_output:3 ~limit:(Process_run.elapsed (patient_deadline ()))
              ~description:"descendant" ~program:"/bin/sh"
              ~arguments:["-c"; "(/bin/sleep 1; printf survived > \"$1\") & printf 123456; exec /bin/sleep 10"; "child"; marker] () in
          check "output is refused at the configured bound"
            (match result with Error refusal -> refusal.reason = Process_run.Output_limit | Ok _ -> false);
          Unix.sleepf 1.25;
          check "descendant cannot execute after overflow" (not (Sys.file_exists marker))));
  run "failed process creation reports the original Unix error" (fun () ->
      check "spawn itself fails with ENOENT"
        (try ignore (Process_run.run_recorded ~limit:(Process_run.elapsed (patient_deadline ())) ~description:"missing"
              ~program:"/this/path/does/not/exist" ~arguments:[] ()); false
         with Unix.Unix_error (Unix.ENOENT, _, _) -> true));
  run "cancellation and callback exceptions clean up without becoming refusals" (fun () ->
      List.iter (fun interruption -> with_pid (fun path ->
          let budget = Graded.Search_control.start {Graded.Search_control.default with max_steps = 1} in
          let callback () = if Sys.file_exists path && (Unix.stat path).st_size > 0 then
              match interruption with `Cancel -> true | `Callback -> failwith "callback failure"
                | `Budget -> Graded.Search_control.step budget; false
            else false in
          let propagated = try
              ignore (Process_run.run_recorded ~cancelled:callback ~limit:(Process_run.elapsed (patient_deadline ()))
                ~description:"interrupted child" ~program:"/bin/sh"
                ~arguments:["-c"; "printf '%d' $$ > \"$1\"; exec /bin/sleep 10"; "child"; path] ()); false
            with Process_run.Cancelled -> interruption = `Cancel
              | Failure message -> interruption = `Callback && message = "callback failure"
              | Graded.Search_control.Resource_limit _ -> interruption = `Budget in
          check "the original interruption propagates" propagated;
          let pid = In_channel.with_open_bin path (fun input -> int_of_string (In_channel.input_all input)) in
          check "interrupted child is already reaped" (reaped pid))) [`Cancel; `Callback; `Budget]);
  run "legacy callers keep their exact timeout and overflow exceptions" (fun () ->
      check "legacy timeout message is unchanged" (try
          ignore (Process_run.run ~limit:(Process_run.elapsed (Deadline.after 0.05)) ~description:"sleep"
            ~program:"/bin/sleep" ~arguments:["10"] ()); false
        with Process_run.Error message -> message = "sleep timed out");
      check "legacy overflow message is unchanged" (try
          ignore (Process_run.run ~max_output:3 ~limit:(Process_run.elapsed (patient_deadline ())) ~description:"noisy child"
            ~program:"/bin/sh" ~arguments:["-c"; "printf '12345'"] ()); false
        with Process_run.Error message -> message = "noisy child exceeded its output limit of 3 bytes"));
  (* Processor time is what a child has actually computed, so contention for
     the machine delays the moment a limit is reached without changing which
     limit decides. Eight computing processes share the group's processor
     limit, so the group exhausts it within a tenth of its elapsed safety net
     unless the whole group receives less than a tenth of one processor. *)
  run "a processor limit stops a computing group however loaded the machine" (fun () ->
      let busy = "printf '%d\\n' $$; for i in 1 2 3 4 5 6 7 8; do (while :; do :; done) & done; wait" in
      match Process_run.run_recorded ~limit:(Process_run.processor 0.5) ~description:"busy group"
              ~program:"/bin/sh" ~arguments:["-c"; busy] () with
      | Ok _ -> check "busy group was refused" false
      | Error refusal ->
          check "the refusal names the exhausted processor limit"
            (refusal.reason = Process_run.Timeout
             && refusal.message = "busy group exceeded its processor-time limit of 0.5 seconds");
          check "the computing leader is already reaped"
            (reaped (int_of_string (String.trim refusal.output))));
  (* A sleeping child computes nothing however long it waits, so its ten
     seconds of sleep, far beyond its processor limit, never exhaust that
     limit: only the elapsed safety net, at ten times the limit, stops it. *)
  run "a processor limit's elapsed safety net stops a blocked child" (fun () ->
      match Process_run.run_recorded ~limit:(Process_run.processor 0.2) ~description:"blocked child"
              ~program:"/bin/sh" ~arguments:["-c"; "printf '%d\\n' $$; exec /bin/sleep 10"] () with
      | Ok _ -> check "blocked child was refused" false
      | Error refusal ->
          check "the refusal reports elapsed time short of the processor limit"
            (refusal.reason = Process_run.Timeout
             && refusal.message = "blocked child timed out after 2 seconds of elapsed time \
                                   without exhausting its processor-time limit of 0.2 seconds");
          check "the blocked child is already reaped" (reaped (int_of_string (String.trim refusal.output))));
  run "a processor limit lets a modest child complete" (fun () ->
      check "the child's output and status are returned"
        (match Process_run.run_recorded ~limit:(Process_run.processor 30.) ~description:"modest child"
                 ~program:"/bin/sh" ~arguments:["-c"; "printf done"] () with
         | Ok result -> result.status = Unix.WEXITED 0 && result.output = "done"
         | Error _ -> false));
  run "processor limits must be positive and finite" (fun () ->
      List.iter (fun seconds ->
          invalid_with "invalid processor limit is rejected" "Process_run.processor: the limit must be positive and finite"
            (fun () -> Process_run.processor seconds))
        [0.; -1.; Float.nan; Float.infinity]);
  (* The busy grandchild has exited and been reaped by the leader before the
     group is measured, so only the leader's reaped-descendant time records
     its work: a fifth of a second of processor time, on any machine. The
     leader stays a shell while it is measured, since a process caught in
     exec cannot be inspected and would count nothing. *)
  run "a child starts with default signal actions and nothing blocked" (fun () ->
      let previous = Sys.signal Sys.sigpipe Sys.Signal_ignore in
      let mask = Unix.sigprocmask Unix.SIG_BLOCK [Sys.sigusr1] in
      Fun.protect ~finally:(fun () -> ignore (Unix.sigprocmask Unix.SIG_SETMASK mask); Sys.set_signal Sys.sigpipe previous)
        (fun () ->
          let program = built (Filename.basename Sys.executable_name) in
          match Process_run.run_recorded ~limit:(Process_run.elapsed (Deadline.after patience))
                  ~description:"signal probe" ~program ~arguments:["--dispositions"] () with
          | Ok result -> check_eq "the child inherits neither the ignored nor the blocked signal" ~show:Fun.id
                           "ignored=false blocked=false" result.output
          | Error refusal -> check ("the probe ran: " ^ refusal.message) false));
  run "a group's processor time includes the descendants it has reaped" (fun () ->
      let input = Unix.openfile "/dev/null" [Unix.O_RDONLY; Unix.O_CLOEXEC] 0 in
      let output, child_output = Unix.pipe ~cloexec:true () in
      let spin = Filename.quote (built (Filename.basename Sys.executable_name)) ^ " --spin 0.2" in
      let script = spin ^ "; printf ready; /bin/sleep 10; :" in
      let pid = Process_group.spawn "/bin/sh" [|"/bin/sh"; "-c"; script|] input child_output child_output in
      Unix.close input;
      Unix.close child_output;
      Fun.protect ~finally:(fun () ->
          Unix.close output;
          (try Process_group.kill pid with Unix.Unix_error _ -> ());
          ignore (Unix.waitpid [] pid)) (fun () ->
          let ready = Bytes.create 5 in
          let rec read offset = if offset < 5 then
              match Unix.read output ready offset (5 - offset) with
              | 0 -> ()
              | count -> read (offset + count) in
          read 0;
          check "the leader reports its descendant finished" (Bytes.to_string ready = "ready");
          let used = Process_group.processor_time pid in
          check "the reaped descendant's processor time is counted" (used >= 0.2)));
  finish ()
