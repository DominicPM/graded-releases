[@@@warning "+4"]

let executable path =
  match Unix.stat path with
  | stat -> stat.st_kind = Unix.S_REG && (try Unix.access path [Unix.X_OK]; true with Unix.Unix_error _ -> false)
  | exception Unix.Unix_error _ -> false

(* Only absolute directories of PATH are searched, so that the working
   directory never supplies the program. *)
let find name =
  let directories = String.split_on_char ':' (Option.value ~default:"" (Sys.getenv_opt "PATH")) in
  List.find_map (fun directory ->
      let path = Filename.concat directory name in
      if directory <> "" && not (Filename.is_relative directory) && executable path then Some path else None) directories

type running = { pid : int; directory : string; name : string; deadline : float }

let start ~program arguments ~directory ~name ?input ~timeout () =
  let path suffix = Filename.concat directory (name ^ suffix) in
  let stdin = match input with
    | Some file -> Unix.openfile (Filename.concat directory file) [Unix.O_RDONLY; O_CLOEXEC] 0
    | None -> Unix.openfile "/dev/null" [Unix.O_RDONLY; O_CLOEXEC] 0 in
  let opened = ref [stdin] in
  Fun.protect ~finally:(fun () -> List.iter Unix.close !opened) (fun () ->
      let output suffix =
        let descriptor = Unix.openfile (path suffix) [Unix.O_WRONLY; O_CREAT; O_EXCL; O_CLOEXEC] 0o600 in
        opened := descriptor :: !opened;
        descriptor in
      let stdout = output ".stdout" in
      let stderr = output ".stderr" in
      let pid = Unix.create_process program (Array.of_list (program :: arguments)) stdin stdout stderr in
      {pid; directory; name; deadline = Unix.gettimeofday () +. timeout})

type outcome = Exited of { status : int; output : string; complaint : string } | Signalled | Timed_out

let finish running =
  let rec wait () =
    match Unix.waitpid [Unix.WNOHANG] running.pid with
    | 0, _ when Unix.gettimeofday () > running.deadline ->
        (try Unix.kill running.pid Sys.sigkill with Unix.Unix_error _ -> ());
        ignore (Unix.waitpid [] running.pid);
        None
    | 0, _ -> Unix.sleepf 0.002; wait ()
    | _, status -> Some status
    | exception Unix.Unix_error (Unix.EINTR, _, _) -> wait () in
  let read suffix =
    try In_channel.with_open_bin (Filename.concat running.directory (running.name ^ suffix)) In_channel.input_all
    with Sys_error _ -> "" in
  match wait () with
  | None -> Timed_out
  | Some (Unix.WEXITED status) -> Exited {status; output = read ".stdout"; complaint = read ".stderr"}
  | Some (Unix.WSIGNALED _ | Unix.WSTOPPED _) -> Signalled

let run ~program arguments ~directory ~name ?input ~timeout () =
  finish (start ~program arguments ~directory ~name ?input ~timeout ())

let first_line complaint =
  let complaint = String.trim complaint in
  let first = match String.index_opt complaint '\n' with
    | Some at -> String.trim (String.sub complaint 0 at)
    | None -> complaint in
  if first = "" then "no reason given" else first
