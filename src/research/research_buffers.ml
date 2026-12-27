[@@@warning "+4"]

(** Buffer queries between the processes of a root; see the interface. *)
module J = Graded_wire.Json
open Research_wire
open Research_endpoint

(* Why a query was refused: a refusal's own reason, which is meant for the
   asker; any other failure is a fault of this process, whose details stay on
   its standard error and are not sent to the peer. *)
let query_reason ~generic = function
  | Graded.Refusal.Refused {reason; _} -> reason
  | exn ->
      (try Graded.Stderr_line.print (Printf.sprintf "graded: a buffer query failed: %s" (Printexc.to_string exn))
       with _ -> ());
      generic

(* The buffer query's form never changes with the build, so that a process of
   any build can ask the authority of any other: [{"graded": "unsaved",
   "uris": [...]}] is answered with the same members, listing the URIs whose
   buffers differ from their files, after which the connection closes. *)
let answer_unsaved unsaved fd query =
  match strings (member "uris" query) with
  | None -> send_line fd ["graded", J.String "refused"; "reason", J.String "the query's uris must be an array of strings"]
  | Some uris ->
      match unsaved uris with
      | dirty -> send_line fd ["graded", J.String "unsaved"; "uris", J.Array (List.map (fun uri -> J.String uri) dirty)]
      | exception exn when not (Graded.Control_exception.is_control exn) ->
          send_line fd ["graded", J.String "refused"; "reason", J.String (query_reason ~generic:"the buffers could not be compared with their files" exn)]

type buffer = { uri : string; version : int; text : string }

(* The second buffer query, [{"graded": "buffers"}], is answered with
   [{"graded": "buffers", "buffers": [{uri, version, text}, ...]}], every
   buffer the editor holds open, after which the connection closes. A
   process without buffers refuses it. Its form, too, never changes. *)
let no_buffers () = Graded.Refusal.refuse "this process holds no editor buffers"

let answer_buffers buffers fd =
  match buffers () with
  | open_ -> send_line fd ["graded", J.String "buffers"; "buffers", J.Array (List.map (fun {uri; version; text} ->
      J.Object ["uri", J.String uri; "version", J.integer version; "text", J.String text]) open_)]
  | exception exn when not (Graded.Control_exception.is_control exn) ->
      send_line fd ["graded", J.String "refused"; "reason", J.String (query_reason ~generic:"the buffers could not be read" exn)]

type buffers = No_editor | Unsaved of string list | Unknown of string

(* Ask the process listening on [fd] which URIs have unsaved buffers. *)
let ask_buffers fd uris =
  match
    (Domain.DLS.get For_test.hook) For_test.Buffers_connected;
    let answer = try
        send_line fd ["graded", J.String "unsaved"; "uris", J.Array (List.map (fun uri -> J.String uri) uris)];
        (Domain.DLS.get For_test.hook) For_test.Buffers_sent;
        let answer = Option.bind (read_line fd) parse_line in
        (Domain.DLS.get For_test.hook) For_test.Buffers_answered;
        answer
      with Unix.Unix_error _ -> None in
    match answer with
    | Some answer when text "graded" answer = Some "unsaved" ->
        (match strings (member "uris" answer) with
         | Some dirty -> Unsaved dirty
         | None -> Unknown "its answer did not list URIs")
    | Some answer when text "graded" answer = Some "refused" ->
        Unknown (Option.value ~default:"it refused the query" (text "reason" answer))
    | _ -> Unknown "it did not answer the query, as a language server built before the query existed would not"
  with
  | buffers -> Unix.close fd; buffers
  | exception error ->
      Unix.close fd;
      Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ())

(* Every language server for a root, whether or not it holds the editor
   endpoint, as one in another window of the same folder does not, answers
   buffer queries at a socket of its own, named by its process. *)
let window_prefix ~root = root_key ~root ^ ".window-"
let window_path ~root pid = Filename.concat (socket_directory ()) (Printf.sprintf "%s%d.sock" (window_prefix ~root) pid)

(* The processes with window sockets for the root, other than this one. *)
let windows ~root =
  let prefix = window_prefix ~root in
  Array.to_list (Sys.readdir (socket_directory ())) |> List.filter_map (fun name ->
      if String.starts_with ~prefix name && Filename.check_suffix name ".sock" then
        let digits = String.sub name (String.length prefix) (String.length name - String.length prefix - 5) in
        match int_of_string_opt digits with
        | Some pid when pid <> Unix.getpid () && string_of_int pid = digits -> Some pid
        | Some _ | None -> None
      else None)

(* Ask one window. A socket no process listens at is left by a server that
   ended without removing it; it is removed once its process is gone. *)
let ask_window ~root pid uris =
  let path = window_path ~root pid in
  let fd = Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
  match Unix.connect fd (Unix.ADDR_UNIX path) with
  | () -> ask_buffers fd uris
  | exception Unix.Unix_error ((Unix.ENOENT | Unix.ECONNREFUSED), _, _) ->
      Unix.close fd;
      (match Unix.kill pid 0 with
       | () -> ()
       | exception Unix.Unix_error (Unix.ESRCH, _, _) -> (try Unix.unlink path with Unix.Unix_error _ -> ())
       | exception Unix.Unix_error _ -> ());
      No_editor
  | exception error -> Unix.close fd; raise error

let editors ~root =
  List.exists (fun pid -> match Unix.kill pid 0 with
      | () -> true
      | exception Unix.Unix_error (Unix.ESRCH, _, _) -> false
      | exception Unix.Unix_error _ -> true) (windows ~root)

let unsaved ?(editor = true) ~root uris =
  let asked = match connect Editor ~root with
    | exception Graded.Refusal.Refused {reason; _} -> Unknown reason
    | exception Unix.Unix_error (error, _, _) -> Unknown ("the research socket cannot be reached: " ^ Unix.error_message error)
    | None -> No_editor
    | Some fd when not editor -> Unix.close fd; No_editor
    | Some fd -> ask_buffers fd uris in
  let windows = match windows ~root with
    | pids -> List.map (fun pid -> match ask_window ~root pid uris with
        | buffers -> buffers
        | exception Unix.Unix_error (error, _, _) -> Unknown ("a window's buffer socket cannot be reached: " ^ Unix.error_message error))
        pids
    | exception (Graded.Refusal.Refused {reason; _} | Sys_error reason) -> [Unknown reason] in
  (* Every editor must answer; the URIs any reports are unsaved. *)
  List.fold_left (fun merged buffers -> match merged, buffers with
      | Unknown _, _ -> merged
      | _, Unknown _ -> buffers
      | No_editor, other | other, No_editor -> other
      | Unsaved left, Unsaved right -> Unsaved (List.sort_uniq String.compare (left @ right)))
    asked windows

(* Ask the process listening on [fd] for its open buffers, or why it gave none. *)
let ask_open fd =
  let answer = try send_line fd ["graded", J.String "buffers"]; Option.bind (read_to_close fd) parse_line with Unix.Unix_error _ -> None in
  Unix.close fd;
  match answer with
  | Some answer when text "graded" answer = Some "buffers" ->
      (try Ok (List.map (fun buffer ->
           {uri = J.field "uri" J.as_string buffer; version = J.field "version" J.as_integer buffer;
            text = J.field "text" J.as_string buffer}) (J.field "buffers" J.as_array answer))
       with J.Schema _ -> Error "its answer did not list its buffers as uri, version and text")
  | Some answer when text "graded" answer = Some "refused" ->
      Error (Option.value ~default:"it refused the query" (text "reason" answer))
  | _ -> Error "it did not answer the query, as a language server built before the query existed would not"

let open_buffers ?(editor = true) ~root () =
  let reached connect = match connect () with
    | None -> []
    | Some fd -> [ask_open fd]
    | exception Unix.Unix_error (error, _, _) -> [Error ("its socket cannot be reached: " ^ Unix.error_message error)]
    | exception Graded.Refusal.Refused {reason; _} -> [Error reason] in
  let asked = if editor then reached (fun () -> connect Editor ~root) else [] in
  let window pid () =
    let fd = Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
    match Unix.connect fd (Unix.ADDR_UNIX (window_path ~root pid)) with
    | () -> Some fd
    | exception Unix.Unix_error ((Unix.ENOENT | Unix.ECONNREFUSED), _, _) -> Unix.close fd; None
    | exception error -> Unix.close fd; raise error in
  let windows = match windows ~root with
    | pids -> List.concat_map (fun pid -> reached (window pid)) pids
    | exception (Graded.Refusal.Refused {reason; _} | Sys_error reason) -> [Error reason] in
  (* A document open in several editors is taken from the first to answer. *)
  List.fold_left (fun (buffers, failures) -> function
      | Ok found -> buffers @ List.filter (fun {uri; _} -> not (List.exists (fun (seen : buffer) -> seen.uri = uri) buffers)) found, failures
      | Error reason -> buffers, reason :: failures) ([], []) (asked @ windows)
  |> fun (buffers, failures) -> buffers, List.rev failures

(* A window's queries are answered on a domain of its own, as the editor
   endpoint's are, so that a server busy in its own loop, as with a long
   request, still answers within the asker's [handshake_seconds]; it looks
   whether to stop every [window_poll] seconds. *)
let window_poll = 0.2

type window = { path : string; stop : bool Atomic.t; domain : unit Domain.t; mutable open_ : bool }

let serve_window listener stop unsaved buffers () =
  Fun.protect ~finally:(fun () -> Unix.close listener) (fun () ->
      let rec answer_waiting () =
        match Unix.accept ~cloexec:true listener with
        | fd, _ ->
            Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
                Unix.clear_nonblock fd;
                match Option.bind (read_line fd) parse_line with
                | Some query when text "graded" query = Some "unsaved" ->
                    (try answer_unsaved unsaved fd query with Unix.Unix_error _ -> ())
                | Some query when text "graded" query = Some "buffers" ->
                    (try answer_buffers buffers fd with Unix.Unix_error _ -> ())
                | Some _ | None -> ());
            answer_waiting ()
        | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK | Unix.EINTR | Unix.ECONNABORTED), _, _) -> () in
      while not (Atomic.get stop) do
        match Unix.select [listener] [] [] window_poll with
        | [], _, _ -> ()
        | _ -> answer_waiting ()
        | exception Unix.Unix_error (Unix.EINTR, _, _) -> ()
      done)

let open_window ?(buffers = no_buffers) ~root ~unsaved () =
  let path = window_path ~root (Unix.getpid ()) in
  (try Unix.unlink path with Unix.Unix_error (Unix.ENOENT, _, _) -> ());
  let listener = Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
  match
    Unix.bind listener (Unix.ADDR_UNIX path);
    Unix.chmod path 0o600;
    Unix.listen listener 8;
    Unix.set_nonblock listener;
    let stop = Atomic.make false in
    stop, Graded.Domain_budget.spawn (serve_window listener stop unsaved buffers)
  with
  | stop, domain -> {path; stop; domain; open_ = true}
  | exception error ->
      Unix.close listener;
      (try Unix.unlink path with Unix.Unix_error _ -> ());
      raise error

let close_window window =
  if window.open_ then (
    window.open_ <- false;
    (try Unix.unlink window.path with Unix.Unix_error _ -> ());
    Atomic.set window.stop true;
    Domain.join window.domain)
