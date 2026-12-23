[@@@warning "+4"]

(** The endpoints of the per-user socket directory; see the interface. *)

module For_test = struct
  type checkpoint = Input_opened | Output_opened | Session_created | Before_client_spawn | After_client_spawn
    | Listener_lock_owned | Listener_bound | Before_listener_spawn | After_listener_spawn
    | Listener_poll | Listener_joined | Client_joined | Socket_closed | Lock_closed
    | Attach_connected | Attach_sent | Attach_answered | Buffers_connected | Buffers_sent | Buffers_answered
    | Before_bridge_spawn | After_bridge_spawn | Before_bridge_channel | Bridge_channel_opened
    | Local_service_created | Local_state_created | Local_connection_created | Local_before_publish | Bridge_retired
    | Bridge_before_response | Bridge_before_reply | Bridge_after_reply | Bridge_before_failure_write | Bridge_forwarded | Route_waiting
  let hook = Domain.DLS.new_key (fun () -> fun (_ : checkpoint) -> ())
  let with_checkpoint callback action =
    let previous = Domain.DLS.get hook in
    match (Domain.DLS.set hook callback; action ()) with
    | value -> Domain.DLS.set hook previous; value
    | exception error ->
        Domain.DLS.set hook previous;
        let backtrace = Printexc.get_raw_backtrace () in
        Printexc.raise_with_backtrace error backtrace
end

type endpoint = Editor | Headless
let description = function Editor -> "language server" | Headless -> "headless research server"

(* Unix socket paths are limited to about 100 bytes on macOS, and the longest
   name beneath the directory (a window's, with its process) is 52 bytes. *)
let longest_name = 52
let path_limit = 103

let socket_directory () =
  let name = Printf.sprintf "graded-%d" (Unix.getuid ()) in
  let usable parent =
    not (Filename.is_relative parent)
    && String.length parent + 1 + String.length name + 1 + longest_name <= path_limit
    && (match[@warning "-4"] Unix.stat parent with {st_kind = Unix.S_DIR; _} -> true | _ -> false | exception Unix.Unix_error _ -> false) in
  (* The user's runtime directory, then the temporary directory, as long as
     sockets fit beneath them; otherwise /tmp, which always does. Processes
     of one user must see the same environment to find each other. *)
  let parent = match List.find_opt (fun variable ->
      match Sys.getenv_opt variable with Some parent -> parent <> "" && usable parent | None -> false)
      ["XDG_RUNTIME_DIR"; "TMPDIR"] with
    | Some variable -> Sys.getenv variable
    | None -> "/tmp" in
  let directory = Filename.concat parent name in
  (try Unix.mkdir directory 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
  let stat = Unix.lstat directory in
  if stat.st_kind <> Unix.S_DIR || stat.st_uid <> Unix.getuid () || stat.st_perm land 0o077 <> 0 then
    Graded.Refusal.refuse "research socket directory must be private and owned by the current user";
  directory

let root_key ~root = Digest.to_hex (Digest.string (Unix.realpath root))

let endpoint_path endpoint ~root =
  let suffix = match endpoint with Editor -> ".sock" | Headless -> ".research.sock" in
  Filename.concat (socket_directory ()) (root_key ~root ^ suffix)

let path ~root = endpoint_path Editor ~root

let connect endpoint ~root =
  let fd = Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
  try Unix.connect fd (Unix.ADDR_UNIX (endpoint_path endpoint ~root)); Some fd with
  | Unix.Unix_error ((Unix.ENOENT | Unix.ECONNREFUSED), _, _) -> Unix.close fd; None
  | exn -> Unix.close fd; raise exn
