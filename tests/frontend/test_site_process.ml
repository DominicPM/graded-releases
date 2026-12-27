(** The HTML publisher's checker and renderer are separate processes. *)
open Check

let receipt_variable = "GRADED_TEST_HTML_PROCESS_RECEIPT"
let behavior_variable = "GRADED_TEST_HTML_PROCESS_BEHAVIOR"

let append path text =
  Out_channel.with_open_gen [Open_creat; Open_append; Open_binary] 0o600 path
    (fun output -> output_string output (text ^ "\n"))

let private_directory directory =
  let stat = Unix.stat directory in
  stat.Unix.st_kind = Unix.S_DIR
  && (Sys.win32 || (stat.st_uid = Unix.getuid () && stat.st_perm land 0o077 = 0))

let check_phase directory =
  let receipt = Sys.getenv receipt_variable in
  append receipt (Printf.sprintf "check %d %s" (Unix.getpid ()) directory);
  if not (private_directory directory) then 9
  else if Sys.getenv_opt behavior_variable = Some "fail" then 7
  else if Sys.getenv_opt behavior_variable = Some "killed" then (Unix.kill (Unix.getpid ()) Sys.sigkill; 8)
  else if Sys.getenv_opt behavior_variable = Some "wait" then begin
    (* The parent signals this phase's parent, itself, through the receipt. *)
    Sys.set_signal Sys.sigterm (Sys.Signal_handle (fun _ -> append receipt "terminated"; exit 15));
    Unix.kill (Unix.getppid ()) Sys.sigterm;
    Unix.sleepf 20.;
    append receipt "not forwarded";
    6
  end
  else if Sys.getenv_opt behavior_variable = Some "report" then begin
    (* This phase asks its parent for a report, which comes back to it. *)
    let answered = Atomic.make false in
    Sys.set_signal Sys.sigusr1 (Sys.Signal_handle (fun _ -> Atomic.set answered true));
    Unix.kill (Unix.getppid ()) Sys.sigusr1;
    let deadline = patient_deadline () in
    while not (Atomic.get answered) && not (Deadline.expired deadline) do Unix.sleepf 0.001 done;
    if Atomic.get answered then (append receipt "reported"; 5) else 6
  end
  else if Sys.getenv_opt behavior_variable = Some "orphan" then begin
    (* This phase ends its parent, a dispatcher the test forked for it, and
       records whether it counts itself abandoned before and after. *)
    append receipt (Printf.sprintf "attached %b" (Site_process.abandoned ()));
    let parent = Unix.getppid () in
    Unix.kill parent Sys.sigkill;
    let deadline = patient_deadline () in
    while Unix.getppid () = parent do
      if Deadline.expired deadline then failwith "the phase was never orphaned";
      Unix.sleepf 0.001
    done;
    append receipt (Printf.sprintf "orphaned %b" (Site_process.abandoned ()));
    0
  end
  else begin
    Out_channel.with_open_bin (Filename.concat directory "documentation.snapshot")
      (fun output -> output_string output "checked");
    0
  end

let render_phase directory =
  let receipt = Sys.getenv receipt_variable in
  if not (private_directory directory) then 9 else begin
    let snapshot = In_channel.with_open_bin (Filename.concat directory "documentation.snapshot") In_channel.input_all in
    append receipt (Printf.sprintf "render %d %s %s" (Unix.getpid ()) directory snapshot);
    0
  end

let lines path =
  In_channel.with_open_text path (fun input -> In_channel.input_lines input)

let fields line = String.split_on_char ' ' line

(* Where a site would be written: its spool is made beside it. *)
let site = Filename.concat (temporary_directory "graded-html-process-site-") "site"

let () = match Site_process.current () with
  | Some _ ->
      (* A phase this executable runs is a helper process, not a test. *)
      helper ();
      exit (Site_process.dispatch ~beside:site ~check:check_phase ~render:render_phase)
  | None ->
      run "HTML checking and rendering use distinct processes and one private spool" (fun () ->
          let receipt = Filename.temp_file "graded-html-process-" ".receipt" in
          Fun.protect ~finally:(fun () -> Sys.remove receipt) (fun () ->
              Unix.putenv receipt_variable receipt;
              Unix.putenv behavior_variable "succeed";
              check "both phases succeed" (Site_process.dispatch ~beside:site ~check:check_phase ~render:render_phase = 0);
              match List.map fields (lines receipt) with
              | [["check"; checker; check_directory]; ["render"; renderer; render_directory; "checked"]] ->
                  check "checker and renderer have different process identities" (checker <> renderer);
                  check "both phases use the same spool" (check_directory = render_directory);
                  check "the spool is beside the site, not in a temporary directory"
                    (Filename.dirname check_directory = Unix.realpath (Filename.dirname site));
                  check "the spool is removed after rendering" (not (Sys.file_exists check_directory))
              | _ -> check "both phases recorded their work" false));
      run "a failed HTML check skips rendering and removes its spool" (fun () ->
          let receipt = Filename.temp_file "graded-html-process-failure-" ".receipt" in
          Fun.protect ~finally:(fun () -> Sys.remove receipt) (fun () ->
              Unix.putenv receipt_variable receipt;
              Unix.putenv behavior_variable "fail";
              check "the check status propagates" (Site_process.dispatch ~beside:site ~check:check_phase ~render:render_phase = 7);
              match List.map fields (lines receipt) with
              | [["check"; _; directory]] ->
                  check "the failed check's spool was removed" (not (Sys.file_exists directory))
              | _ -> check "rendering did not start" false));
      run "a phase killed by the system reports the shell's status and removes its spool" (fun () ->
          let receipt = Filename.temp_file "graded-html-process-killed-" ".receipt" in
          Fun.protect ~finally:(fun () -> Sys.remove receipt) (fun () ->
              Unix.putenv receipt_variable receipt;
              Unix.putenv behavior_variable "killed";
              check_eq "SIGKILL is status 137" ~show:string_of_int 137
                (reporting ["the checking process was stopped by SIGKILL, which is how the operating system ends a process when memory runs out"]
                   (fun () -> Site_process.dispatch ~beside:site ~check:check_phase ~render:render_phase));
              match List.map fields (lines receipt) with
              | [["check"; _; directory]] -> check "the killed check's spool was removed" (not (Sys.file_exists directory))
              | _ -> check "rendering did not start" false));
      run "a termination of the public process reaches the phase and removes its spool" (fun () ->
          let receipt = Filename.temp_file "graded-html-process-forward-" ".receipt" in
          Fun.protect ~finally:(fun () -> Sys.remove receipt) (fun () ->
              Unix.putenv receipt_variable receipt;
              Unix.putenv behavior_variable "wait";
              check_eq "the phase's own status propagates" ~show:string_of_int 15
                (Site_process.dispatch ~beside:site ~check:check_phase ~render:render_phase);
              match List.map fields (lines receipt) with
              | [["check"; _; directory]; ["terminated"]] ->
                  check "the interrupted run's spool was removed" (not (Sys.file_exists directory))
              | _ -> check "the phase received the termination" false));
      run "a request for a report reaches the phase and leaves the public process running" (fun () ->
          let receipt = Filename.temp_file "graded-html-process-report-" ".receipt" in
          Fun.protect ~finally:(fun () -> Sys.remove receipt) (fun () ->
              Unix.putenv receipt_variable receipt;
              Unix.putenv behavior_variable "report";
              check_eq "the phase answered the request" ~show:string_of_int 5
                (Site_process.dispatch ~beside:site ~check:check_phase ~render:render_phase);
              check "the phase recorded the request" (List.mem "reported" (lines receipt))));
      run "a publication killed outright is cleaned up by the next one" (fun () ->
          let leftover owner =
            let directory = Filename.temp_dir ~temp_dir:(Filename.dirname site) ~perms:0o700 "graded-html-snapshot-" "" in
            Out_channel.with_open_bin (Filename.concat directory "owner") (fun channel -> output_string channel owner);
            directory in
          let dead = leftover "999999" and live = leftover (string_of_int (Unix.getpid ())) in
          (* A running process that took the ID of one long gone. *)
          let reused = leftover (string_of_int (Unix.getpid ())) in
          let long_ago = Unix.gettimeofday () -. Graded_presentation.Site_directory.abandoned_after -. 3600. in
          Unix.utimes (Filename.concat reused "owner") long_ago long_ago;
          Fun.protect ~finally:(fun () -> Graded_host.File_tree.remove live) (fun () ->
              Site_process.with_snapshot_directory ~beside:site (fun _ -> ());
              check "a dead owner's directory is removed" (not (Sys.file_exists dead));
              check "a running owner's directory is kept" (Sys.file_exists live);
              check "a directory older than any publication is removed, whoever has its owner's ID"
                (not (Sys.file_exists reused))));
      run "only a phase whose parent has gone is abandoned" (fun () ->
          check "the public process is never abandoned" (not (Site_process.abandoned ()));
          let receipt = Filename.temp_file "graded-html-process-" ".receipt" in
          Fun.protect ~finally:(fun () -> Sys.remove receipt) (fun () ->
              Unix.putenv receipt_variable receipt;
              Unix.putenv behavior_variable "orphan";
              (match Unix.fork () with
               | 0 -> Unix._exit (Site_process.dispatch ~beside:site ~check:(fun _ -> 0) ~render:(fun _ -> 0))
               | dispatcher -> ignore (Unix.waitpid [] dispatcher));
              let reported () = List.filter (fun line -> not (String.starts_with ~prefix:"check " line)) (lines receipt) in
              let deadline = patient_deadline () in
              while List.length (reported ()) < 2 do
                if Deadline.expired deadline then failwith "the orphaned phase never reported";
                Unix.sleepf 0.001
              done;
              check_eq "a phase is abandoned exactly once its parent has gone" ~show:(String.concat "; ")
                ["attached false"; "orphaned true"] (reported ())));
      finish ()
