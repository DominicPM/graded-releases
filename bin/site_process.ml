(** Fresh-process phases of documentation publication; see the interface. *)

type phase = Check | Render

let phase_variable = "GRADED_INTERNAL_HTML_PHASE"
let directory_variable = "GRADED_INTERNAL_HTML_SNAPSHOT_DIRECTORY"

let variable name entry =
  let prefix = name ^ "=" in
  String.starts_with ~prefix entry

let private_directory path =
  let stat = Unix.lstat path in
  if stat.Unix.st_kind <> Unix.S_DIR || (not Sys.win32 &&
      (stat.st_uid <> Unix.getuid () || stat.st_perm land 0o077 <> 0)) then
    Graded.Refusal.refuse "the private HTML snapshot path is not an owned private directory";
  Unix.realpath path

let current () =
  match Sys.getenv_opt phase_variable, Sys.getenv_opt directory_variable with
  | None, None -> None
  | Some phase, Some directory ->
      let phase = match phase with
        | "check" -> Check
        | "render" -> Render
        | _ -> Graded.Refusal.refuse "the private HTML publication phase is invalid" in
      Some (phase, private_directory directory)
  | _ -> Graded.Refusal.refuse "the private HTML publication request is incomplete"

let snapshot_prefix = "graded-html-snapshot-"
let owner_file = "owner"

(* A directory with no owner may be one another run has only just created. *)
let unowned_lifetime = 24. *. 3600.

(* Whether a private directory was left by a publication that cannot return
   to it: a process killed outright runs no cleanup of its own. The owner
   file is written once, as the directory is made. *)
let abandoned_directory path (stat : Unix.stats) =
  let owner = Filename.concat path owner_file in
  match In_channel.with_open_bin owner In_channel.input_all |> String.trim |> int_of_string_opt,
        (Unix.lstat owner).st_mtime with
  | Some pid, since -> Graded_presentation.Site_directory.abandoned ~pid ~since
  | None, since -> Unix.gettimeofday () -. since > Graded_presentation.Site_directory.abandoned_after
  | exception (Sys_error _ | Unix.Unix_error _) -> Unix.gettimeofday () -. stat.st_mtime > unowned_lifetime

let remove_abandoned parent =
  Array.iter (fun name ->
      let path = Filename.concat parent name in
      if String.starts_with ~prefix:snapshot_prefix name then
        match Unix.lstat path with
        | exception Unix.Unix_error _ -> ()
        | stat ->
            if stat.st_kind = Unix.S_DIR && (Sys.win32 || (stat.st_uid = Unix.getuid () && stat.st_perm land 0o077 = 0))
               && abandoned_directory path stat
            then (try Graded_host.File_tree.remove path with Unix.Unix_error _ | Sys_error _ -> ()))
    (try Sys.readdir parent with Sys_error _ -> [||])

let with_snapshot_directory ~beside action =
  let parent = Filename.dirname beside in
  Graded_core.File.make_directory parent;
  remove_abandoned parent;
  let directory = Filename.temp_dir ~temp_dir:parent ~perms:0o700 snapshot_prefix "" |> Unix.realpath in
  Out_channel.with_open_bin (Filename.concat directory owner_file)
    (fun channel -> output_string channel (string_of_int (Unix.getpid ())));
  Fun.protect
    ~finally:(fun () ->
      if Graded_host.File_tree.exists directory then
        Graded_host.File_tree.remove directory)
    (fun () -> action directory)

let environment phase directory ~runtime_events =
  let trace = match runtime_events with
    | None -> []
    | Some path ->
        ["OCAML_RUNTIME_EVENTS_START", "1"; "OCAML_RUNTIME_EVENTS_PRESERVE", "1"; "OCAML_RUNTIME_EVENTS_DIR", path] in
  let inherited = Unix.environment () |> Array.to_list
    |> List.filter (fun entry ->
        not (variable phase_variable entry || variable directory_variable entry
             || List.exists (fun (name, _) -> variable name entry) trace)) in
  Array.of_list ((phase_variable ^ "=" ^ (match phase with Check -> "check" | Render -> "render"))
                 :: (directory_variable ^ "=" ^ directory)
                 :: (List.map (fun (name, value) -> name ^ "=" ^ value) trace @ inherited))

let executable () =
  if Filename.is_relative Sys.executable_name then Filename.concat (Sys.getcwd ()) Sys.executable_name
  else Sys.executable_name

let rec wait child =
  match Unix.waitpid [] child with
  | _, status -> status
  | exception Unix.Unix_error (Unix.EINTR, _, _) -> wait child

(* The status a shell would report. [Unix.process_status] carries OCaml's own
   negative numbers for the signals it knows. *)
let status phase = function
  | Unix.WEXITED code -> code
  | Unix.WSIGNALED signal | Unix.WSTOPPED signal ->
      Graded.Stderr_line.print (Printf.sprintf "graded_cli html: the %s process was stopped by %s%s"
        (match phase with Check -> "checking" | Render -> "rendering")
        (Sys.signal_to_string signal)
        (if signal = Sys.sigkill then ", which is how the operating system ends a process when memory runs out" else ""));
      128 + Sys.signal_to_int signal

(* The signals that end the public process politely. It passes each to the
   running phase and waits, so that the phase stops with it and the private
   directory is removed afterwards. *)
let forwarded = [Sys.sighup; Sys.sigint; Sys.sigterm]

let run phase ~snapshot_directory =
  let snapshot_directory = private_directory snapshot_directory in
  let program = executable () in
  let runtime_events = match phase with
    | Check -> Option.map private_directory (Sys.getenv_opt "GRADED_HTML_RUNTIME_EVENTS_DIR")
    | Render -> None in
  let child = ref None and received = ref None in
  let send signal = Option.iter (fun pid ->
      try Unix.kill pid signal with Unix.Unix_error (Unix.ESRCH, _, _) -> ()) !child in
  let previous = List.map (fun signal ->
      signal, Sys.signal signal (Sys.Signal_handle (fun signal -> received := Some signal; send signal))) forwarded in
  (* A request for a report goes to the running phase, which answers it; it
     does not end this process, and one made before the phase starts is
     dropped rather than sent to a phase not yet ready to answer it. *)
  let previous = (Sys.sigusr1, Sys.signal Sys.sigusr1 (Sys.Signal_handle (fun _ -> send Sys.sigusr1))) :: previous in
  Fun.protect ~finally:(fun () -> List.iter (fun (signal, behaviour) -> Sys.set_signal signal behaviour) previous)
    (fun () ->
       let pid = Unix.create_process_env program Sys.argv (environment phase snapshot_directory ~runtime_events)
           Unix.stdin Unix.stdout Unix.stderr in
       child := Some pid;
       Option.iter send !received;
       Option.iter (fun _ -> Printf.eprintf "graded_cli html: checking runtime events PID %d\n%!" pid) runtime_events;
       status phase (wait pid))

(* The process that started this phase, while it is one. *)
let parent = Atomic.make None

let abandoned () = match Atomic.get parent with
  | Some pid -> Unix.getppid () <> pid
  | None -> false

let dispatch ~beside ~check ~render =
  match current () with
  | Some (phase, directory) ->
      Atomic.set parent (Some (Unix.getppid ()));
      (match phase with Check -> check directory | Render -> render directory)
  | None ->
      with_snapshot_directory ~beside (fun directory ->
          match run Check ~snapshot_directory:directory with
          | 0 -> run Render ~snapshot_directory:directory
          | failure -> failure)
