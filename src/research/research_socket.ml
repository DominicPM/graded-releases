[@@@warning "+4"]

(** The per-user socket that attaches MCP clients to the live editor
    authority, and the router that serves an agent from it or from a
    standalone service; see the interface. *)
module J = Graded_wire.Json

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

let socket_directory () =
  (* Unix socket paths are limited to about 100 bytes on macOS. A build or
     application-specific TMPDIR may already exceed that before the name is
     appended, and differs between editor and agent processes. *)
  let directory = Filename.concat "/tmp" (Printf.sprintf "graded-%d" (Unix.getuid ())) in
  (try Unix.mkdir directory 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
  let stat = Unix.lstat directory in
  if stat.st_kind <> Unix.S_DIR || stat.st_uid <> Unix.getuid () || stat.st_perm land 0o077 <> 0 then
    failwith "research socket directory must be private and owned by the current user";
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

(* The attachment handshake: before any MCP message, the agent's process says
   which bridge protocol it speaks and its build, and the authority answers
   with its own and whether it attaches. Each is one JSON line, read a byte at
   a time so that nothing after it is consumed. A buffer query takes the
   handshake's place on a connection of its own; a batch's destinations fit
   its bound many times.

   The bridge relays MCP lines by their top-level members alone, so builds
   that speak one protocol interoperate: a rebuilt authority still serves
   bridges started before it, and a running one bridges started after it. *)
let protocol = 1
let handshake_bytes = 256 * 1024
let handshake_seconds = 10.

let read_line fd =
  let buffer = Buffer.create 128 and byte = Bytes.create 1 in
  let deadline = Deadline.after handshake_seconds in
  let rec next () =
    if Buffer.length buffer > handshake_bytes || Deadline.expired deadline then None
    else match Unix.select [fd] [] [] (Deadline.remaining deadline) with
      | [], _, _ -> None
      | _ ->
          if Unix.read fd byte 0 1 = 0 then None
          else if Bytes.get byte 0 = '\n' then Some (Buffer.contents buffer)
          else (Buffer.add_char buffer (Bytes.get byte 0); next ())
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> next () in
  try next () with Unix.Unix_error _ -> None

let write_all fd text = Mcp_server.write_all fd text

(* A relayed line waits for as long as its authority takes to read it: a
   slow authority is not a departed one, which closes its connection. *)
let relay_all fd text = Mcp_server.write_all ~seconds:infinity fd text

let send_line fd fields = write_all fd (J.encode (J.Object fields) ^ "\n")
(* A line is parsed within the transport's own bounds, so that the bridge
   follows every message the session could send or receive: requests within
   the agent protocol's limits, and responses, which the session nests a few
   levels deeper and whose values it does not count. Every JSON value takes at
   least one byte, so the byte limit bounds their number. *)
let parse_line line =
  let {Graded_wire.Limits.max_bytes; max_depth; _} = Graded_wire.Limits.agent in
  try Some (J.parse ~max_bytes ~max_depth:(2 * max_depth) ~max_nodes:max_bytes line) with J.Error _ -> None
(* A line that is not an object has no members, rather than a schema error:
   the bridge forwards whatever it cannot read. *)
let[@warning "-4"] member name json = match json with J.Object _ -> J.member_opt name json | _ -> None

(* The named top-level members of a line, read within the same bounds
   without building the rest of it, such as a call's arguments or a result:
   all the bridge follows of most messages. *)
let line_members names line =
  let {Graded_wire.Limits.max_bytes; max_depth; _} = Graded_wire.Limits.agent in
  try J.members ~max_bytes ~max_depth:(2 * max_depth) ~max_nodes:max_bytes names line with J.Error _ -> []
let[@warning "-4"] text name json = match member name json with Some (J.String value) -> Some value | _ -> None

(* Only an array of strings is a list of strings. *)
let[@warning "-4"] strings = function
  | Some (J.Array items) ->
      List.fold_right (fun item strings -> match item, strings with
          | J.String text, Some strings -> Some (text :: strings)
          | _ -> None) items (Some [])
  | _ -> None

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
          send_line fd ["graded", J.String "refused"; "reason", J.String (Printexc.to_string exn)]

type buffer = { uri : string; version : int; text : string }

(* The second buffer query, [{"graded": "buffers"}], is answered with
   [{"graded": "buffers", "buffers": [{uri, version, text}, ...]}], every
   buffer the editor holds open, after which the connection closes. A
   process without buffers refuses it. Its form, too, never changes. *)
let no_buffers () = failwith "this process holds no editor buffers"

let answer_buffers buffers fd =
  match buffers () with
  | open_ -> send_line fd ["graded", J.String "buffers"; "buffers", J.Array (List.map (fun {uri; version; text} ->
      J.Object ["uri", J.String uri; "version", J.integer version; "text", J.String text]) open_)]
  | exception exn when not (Graded.Control_exception.is_control exn) ->
      send_line fd ["graded", J.String "refused"; "reason", J.String (match exn with
          | Failure reason -> reason | exn -> Printexc.to_string exn)]

exception Occupied

(* How a refusal reads, and whether the bridge may try again while the same
   authority runs: only its capacity, never its protocol, can change. *)
let refusal ~build ~retry reason =
  ["graded", J.String "refused"; "protocol", J.integer protocol; "build", J.String build;
   "retry", J.Bool retry; "reason", J.String reason]

(* Whether another process accepts connections at a socket path. A stale
   socket from a process that has gone refuses them. *)
let live path =
  (* Only a socket can be stale. *)
  match[@warning "-4"] Unix.lstat path with
  | {st_kind = Unix.S_SOCK; _} ->
      let fd = Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
      Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
          match Unix.connect fd (Unix.ADDR_UNIX path) with
          | () -> true
          | exception Unix.Unix_error ((Unix.ECONNREFUSED | Unix.ENOENT), _, _) -> false
          | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK), _, _) -> true)
  | _ -> false
  | exception Unix.Unix_error (Unix.ENOENT, _, _) -> false

(* Whether a locked descriptor is still the lock file at its path, which
   cleaning of the temporary directory may have removed or replaced. *)
let current_lock fd path =
  let held = Unix.fstat fd in
  match Unix.lstat path with
  | named -> named.st_dev = held.st_dev && named.st_ino = held.st_ino
  | exception Unix.Unix_error (Unix.ENOENT, _, _) -> false

(* The listener multiplexes lightweight protocol domains over the research
   service's own bounded scheduler.  Limiting attachments to the number of
   checking workers makes idle clients consume scarce slots and forces an
   ordinary four-agent session into independent standalone authorities. The
   process's domain budget sets how many it serves, and how many connections,
   in their handshake or served, it reads at once. *)
let max_clients = Graded.Domain_budget.clients

(* The listener keeps a duplicate until joining the client. It can therefore
   interrupt the connection without racing the serving domain's close or a
   subsequent reuse of the original descriptor. *)
type client = { fd : Unix.file_descr; control_fd : Unix.file_descr; mutable domain : unit Domain.t option;
                done_ : bool Atomic.t; mutable serving : bool }
type t = {stop : unit -> unit; close : unit -> unit; connected : unit -> int}

let join (client : client) =
  let domain = client.domain in
  client.domain <- None;
  match Option.iter Domain.join domain with
  | () -> Unix.close client.control_fd
  | exception error ->
      Unix.close client.control_fd;
      Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ())

let listen ?(wait = 0.) ?(endpoint = Editor) ?(buffers = no_buffers) ~root ~build ~unsaved session =
  let checkpoint_owner = ref (Some (Domain.DLS.get For_test.hook)) in
  let checkpoint phase = match !checkpoint_owner with Some callback -> callback phase | None -> () in
  let program = match endpoint with Editor -> "graded_lsp" | Headless -> "graded_mcp" in
  let path = endpoint_path endpoint ~root in
  let lock_open = ref false and socket_open = ref false and bound = ref false in
  let close_fd opened fd = if !opened then (opened := false; Unix.close fd) in
  let unlink () = if !bound then (
    bound := false;
    try Unix.unlink path with Unix.Unix_error (Unix.ENOENT, _, _) -> ()) in
  let lock_path = path ^ ".lock" in
  let open_lock () = Unix.openfile lock_path [Unix.O_CREAT; Unix.O_RDWR; Unix.O_CLOEXEC] 0o600 in
  let lock_fd = ref (open_lock ()) in
  lock_open := true;
  match
    let deadline = Deadline.after wait in
    let again () = if Deadline.expired deadline then raise Occupied else Unix.sleepf 0.05 in
    (* The lock excludes listeners only while its file is the one at its path,
       and a live socket is never replaced, even by the lock's holder. *)
    let rec acquire () =
      match Unix.lockf !lock_fd Unix.F_TLOCK 0 with
      | () when not (current_lock !lock_fd lock_path) ->
          close_fd lock_open !lock_fd;
          lock_fd := open_lock ();
          lock_open := true;
          acquire ()
      | () when live path -> Unix.lockf !lock_fd Unix.F_ULOCK 0; again (); acquire ()
      | () -> ()
      | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EACCES), _, _) -> again (); acquire () in
    acquire ();
    checkpoint For_test.Listener_lock_owned;
    if Sys.file_exists path then Unix.unlink path;
    let socket = Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
    socket_open := true;
    match
      Unix.bind socket (Unix.ADDR_UNIX path);
      bound := true;
      Unix.chmod path 0o600;
      Unix.listen socket Graded.Domain_budget.connections;
      checkpoint For_test.Listener_bound;
      (* The existing connection allowance is also the tracking storage bound.
         Occupied option wrappers are prepared before publication; taking a slot
         for reaping returns that same wrapper, without a filtered-list copy. *)
      let stopped = Atomic.make false
      and clients = Array.make Graded.Domain_budget.connections None
      and lock = Mutex.create () in
      (* A client attaches, whatever its build, if it speaks this bridge
         protocol and while fewer than [max_clients] are served; otherwise it
         is told why it was refused and whether it may retry. A buffer query
         is answered whatever the asker's build, and never counts as a client
         served. A connection that begins with neither is closed unanswered. *)
      let attach client =
        match Option.bind (read_line client.fd) parse_line with
        | Some query when text "graded" query = Some "unsaved" -> answer_unsaved unsaved client.fd query; false
        | Some query when text "graded" query = Some "buffers" -> answer_buffers buffers client.fd; false
        | Some hello when text "graded" hello = Some "attach" ->
            let theirs = Option.value ~default:"unknown" (text "build" hello) in
            let refused = match member "protocol" hello with
              | Some version when version = J.integer protocol -> None
              | spoken ->
                  (* Only a number is a protocol version. *)
                  let[@warning "-4"] spoken = match spoken with
                    | Some (J.Number version) -> "protocol " ^ version
                    | _ -> "no bridge protocol, as a build from before bridge protocols would" in
                  Some (false, Printf.sprintf "the %s (build %s) speaks bridge protocol %d, but graded_mcp (build %s) speaks %s"
                          (description endpoint) build protocol theirs spoken) in
            let refused = if Option.is_some refused then refused else Mutex.protect lock (fun () ->
                if Array.fold_left (fun count -> function
                    | Some client when client.serving && not (Atomic.get client.done_) -> count + 1
                    | _ -> count) 0 clients >= max_clients then
                  Some (true, Printf.sprintf "the %s already serves %d agents" (description endpoint) max_clients)
                else (client.serving <- true; None)) in
            (match refused with
             | None -> send_line client.fd ["graded", J.String "attached"; "protocol", J.integer protocol; "build", J.String build]; true
             | Some (retry, reason) -> send_line client.fd (refusal ~build ~retry reason); false)
        | _ -> false in
      (* Static exception frames cover ownership immediately, including all setup
         allocations after acquiring a channel or a session. Mark completion before
         diagnostic rendering so an exhausted logger cannot strand a client. *)
      let serve client () =
        match
            (match Unix.in_channel_of_descr client.fd with
             | input ->
                 (match
                    checkpoint For_test.Input_opened;
                    if attach client then (
                      let fd = Unix.dup ~cloexec:true client.fd in
                      match Unix.out_channel_of_descr fd with
                      | output ->
                          (match
                             checkpoint For_test.Output_opened;
                             let owned : Mcp_server.session = session () in
                             match
                               checkpoint For_test.Session_created;
                               Mcp_server.serve (Mcp_server.create ~load:owned.load ~version:build owned.tools) input output
                             with
                             | () -> owned.finish ()
                             | exception error -> owned.finish (); Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ())
                           with
                           | () -> close_out_noerr output
                           | exception error -> close_out_noerr output; Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ()))
                      | exception error -> Unix.close fd; Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ()))
                  with
                  | () -> close_in_noerr input
                  | exception error -> close_in_noerr input; Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ()))
             | exception error -> Unix.close client.fd; Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ()));
            ()
        with
        | () -> Atomic.set client.done_ true
        | exception (Sys_error _ | Unix.Unix_error _) -> Atomic.set client.done_ true
        | exception error ->
            Atomic.set client.done_ true;
            (try Graded.Stderr_line.print (Printf.sprintf "%s: an agent connection failed: %s" program
                                             (Printexc.to_string error))
             with _ -> ()) in
      (* A client that has finished is joined whether or not another arrives: its
         connection ends only once the listener's duplicate of it is closed too,
         and an agent awaits that end before exiting. One that finishes while the
         listener waits for a connection is therefore joined within that wait, the
         same delay as accepting one. *)
      let rec scan_finished index =
        if index = Array.length clients then None else
          match clients.(index) with
          | Some client as entry when Atomic.get client.done_ -> clients.(index) <- None; entry
          | _ -> scan_finished (index + 1) in
      let take_finished_locked () = scan_finished 0 in
      let take_finished () = Mutex.protect lock take_finished_locked in
      let rec reap () = match take_finished () with
        | None -> ()
        | Some client -> join client; reap () in
      let report phase error =
        try Graded.Stderr_line.print (Printf.sprintf "%s: cannot %s an agent connection: %s" program phase
                                        (Printexc.to_string error))
        with
        | Sys.Break -> Atomic.set stopped true; raise Sys.Break
        | _ -> () in
      (* A connection the listener cannot serve now is told so, rather than
         closed unanswered, so that its bridge retries rather than giving up.
         Reading what has arrived of its handshake first avoids resetting the
         connection before the refusal is read. *)
      let turn_away fd reason =
        try
          Mcp_server.write_all ~seconds:0.2 fd (J.encode (J.Object (refusal ~build ~retry:true reason)) ^ "\n");
          Unix.shutdown fd Unix.SHUTDOWN_SEND;
          let scratch = Bytes.create 4096 in
          let rec discard total =
            if total < handshake_bytes then
              match Unix.read fd scratch 0 (Bytes.length scratch) with
              | 0 -> ()
              | count -> discard (total + count) in
          discard 0
        with Unix.Unix_error _ -> () in
      let start_client fd =
        (* The accepted descriptor is owned before any metadata is allocated. *)
        match
          let tracked = ref false and handed = ref false in
          match Unix.dup ~cloexec:true fd with
          | control_fd ->
              (match
                 let client = {fd; control_fd; domain = None; done_ = Atomic.make false; serving = false} in
                 let entry = Some client and decision = Atomic.make 0 in
                 let run () =
                   while Atomic.get decision = 0 do Domain.cpu_relax () done;
                   if Atomic.get decision = 1 then serve client () in
                 let rec reserve index =
                   if index = Array.length clients then false
                   else if Option.is_none clients.(index) then (
                     clients.(index) <- entry;
                     tracked := true;
                     true)
                   else reserve (index + 1) in
                 let publish_locked () = reserve 0 in
                 if Mutex.protect lock publish_locked then (
                   match
                     checkpoint For_test.Before_client_spawn;
                     Graded.Domain_budget.spawn run
                   with
                   | domain ->
                       (* No child work starts until its opaque handle has been
                          allocated and published. Failure joins outside [lock]. *)
                       (match
                          let owned = Some domain in
                          checkpoint For_test.After_client_spawn;
                          let commit () =
                            client.domain <- owned;
                            handed := true;
                            Atomic.set decision 1 in
                          Mutex.protect lock commit
                        with
                        | () -> ()
                        | exception error ->
                            Atomic.set decision 2;
                            (match Domain.join domain with
                             | () ->
                                 Atomic.set client.done_ true;
                                 Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ())
                             | exception join_error ->
                                 Atomic.set client.done_ true;
                                 Printexc.raise_with_backtrace join_error (Printexc.get_raw_backtrace ())))
                   | exception error ->
                       Atomic.set client.done_ true;
                       Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ()))
               with
               | () ->
                   if not !tracked then Unix.close control_fd;
                   !handed
               | exception error ->
                   if not !tracked then Unix.close control_fd;
                   Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ()))
          | exception error -> Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ())
        with
        | handed ->
            if not handed then (
              turn_away fd (Printf.sprintf "the %s already tracks %d connections" (description endpoint) (Array.length clients));
              try Unix.close fd with error -> report "close" error)
        | exception error ->
            if not (Graded.Control_exception.is_control error) then
              turn_away fd (Printf.sprintf "the %s cannot serve another agent now: %s" (description endpoint) (Printexc.to_string error));
            (try Unix.close fd with close_error -> report "close" close_error);
            report "serve" error in
      let cycle () =
        checkpoint For_test.Listener_poll;
        let ready, _, _ = try Unix.select [socket] [] [] 0.2 with Unix.Unix_error (Unix.EINTR, _, _) -> [], [], [] in
        reap ();
        (* Dispatch directly from the native accept result: no optional
           descriptor wrapper can fail after acceptance but before ownership. *)
        if ready <> [] && not (Atomic.get stopped) then
          match Unix.accept ~cloexec:true socket with
          | fd, _ -> start_client fd
          | exception Unix.Unix_error ((Unix.EINTR | Unix.EAGAIN | Unix.EWOULDBLOCK | Unix.ECONNABORTED), _, _) -> ()
          | exception Unix.Unix_error ((Unix.EMFILE | Unix.ENFILE | Unix.ENOBUFS | Unix.ENOMEM) as error, _, _) ->
              (try Graded.Stderr_line.print (Printf.sprintf "%s: cannot accept an agent connection: %s" program
                                               (Unix.error_message error))
               with _ -> ());
              (try Unix.sleepf 0.2 with _ -> ())
      in
      let decision = Atomic.make 0 and listener = ref None and closed = Atomic.make false
      and reported = ref false in
      let failed = ref false and first_error = ref Exit in
      let remember error =
        if error == Sys.Break || not !failed then (failed := true; first_error := error) in
      let attempt action = try action () with error -> remember error in
      let join_listener () =
        let owned = !listener in
        listener := None;
        Option.iter Domain.join owned;
        checkpoint For_test.Listener_joined in
      let close_socket () = close_fd socket_open socket; checkpoint For_test.Socket_closed in
      let shutdown_clients () =
        for index = 0 to Array.length clients - 1 do
          match clients.(index) with
          | None -> ()
          | Some client when not (Atomic.get client.done_) ->
              (try Unix.shutdown client.control_fd Unix.SHUTDOWN_ALL with
               | Unix.Unix_error (Unix.ENOTCONN, _, _) -> ()
               | error -> remember error)
          | Some _ -> ()
        done in
      let join_clients () =
        for index = 0 to Array.length clients - 1 do
          match clients.(index) with
          | None -> ()
          | Some client ->
              clients.(index) <- None;
              (try join client; checkpoint For_test.Client_joined with error -> remember error)
        done in
      let close_lock () = close_fd lock_open !lock_fd; checkpoint For_test.Lock_closed in
      (* Every callback and error slot exists before the listener can run.
         Draining continues after a failed join/diagnostic; no lock spans joins.
         The root is released before any client is drained, so that a
         successor, such as a restarted editor's server, can listen at once
         while sessions here wind down: the path is unlinked while the lock
         still excludes that successor. *)
      let releasing = [join_listener; unlink; close_socket; close_lock]
      and draining = [shutdown_clients; join_clients] in
      let raise_first () =
        if !failed then (
          let error = !first_error in
          first_error := Exit;
          failed := false;
          Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ())) in
      let released = Atomic.make false in
      let release () =
        if not (Atomic.exchange released true) then (
          Atomic.set stopped true;
          List.iter attempt releasing) in
      let stop () = release (); raise_first () in
      let close () =
        if not (Atomic.exchange closed true) then (
          release ();
          List.iter attempt draining;
          checkpoint_owner := None;
          raise_first ()) in
      let connected () = Mutex.protect lock (fun () -> Array.fold_left (fun count -> function
          | Some client when not (Atomic.get client.done_) -> count + 1
          | Some _ | None -> count) 0 clients) in
      let server = {stop; close; connected} in
      let run () =
        while Atomic.get decision = 0 do Domain.cpu_relax () done;
        if Atomic.get decision = 1 then (
          while not (Atomic.get stopped) do
            match cycle () with
            | () -> reported := false
            | exception Sys.Break -> Atomic.set stopped true; raise Sys.Break
            | exception error ->
                if not !reported then (reported := true; report "poll" error);
                (try Unix.sleepf 0.001 with
                 | Sys.Break -> Atomic.set stopped true; raise Sys.Break
                 | _ -> ())
          done) in
      (match
         checkpoint For_test.Before_listener_spawn;
         Graded.Domain_budget.spawn run
       with
       | domain ->
           (match
              let owned = Some domain in
              checkpoint For_test.After_listener_spawn;
              listener := owned;
              Atomic.set decision 1;
              server
            with
            | server -> server
            | exception error ->
                Atomic.set decision 2;
                (match Domain.join domain with
                 | () -> close (); Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ())
                 | exception join_error -> close (); Printexc.raise_with_backtrace join_error (Printexc.get_raw_backtrace ())))
       | exception error -> close (); Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ()))
    with
    | server -> server
    | exception error ->
        checkpoint_owner := None;
        (match close_fd socket_open socket with
         | () -> unlink (); Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ())
         | exception close_error -> unlink (); Printexc.raise_with_backtrace close_error (Printexc.get_raw_backtrace ()))
  with
  | server -> server
  | exception error ->
      checkpoint_owner := None;
      close_fd lock_open !lock_fd;
      Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ())

let stop server = server.stop ()
let close server = server.close ()
let connected server = server.connected ()

(* Pursuing the root's socket while another process holds it. *)
type claim = {
  mutable listener : t option;
  mutable abandoned : bool;
  mutable waited : bool;
  mutable next : Deadline.t;
  attempt : unit -> t;
  interval : float;
  report : string -> unit;
}

let try_claim claim =
  claim.next <- Deadline.after claim.interval;
  match claim.attempt () with
  | listener ->
      claim.listener <- Some listener;
      if claim.waited then claim.report "the other server has released the theory root, so agents can now attach to this one"
  | exception Occupied ->
      if not claim.waited then (
        claim.waited <- true;
        claim.report (Printf.sprintf "another server serves agents for this theory root; this one takes over their attachment once that server releases it, trying every %g s" claim.interval))
  | exception Unix.Unix_error (error, operation, _) ->
      claim.abandoned <- true;
      claim.report (Printf.sprintf "the research socket is unavailable (%s: %s); live MCP attachment is disabled" operation (Unix.error_message error))
  | exception (Failure reason | Graded.Kernel.Refused reason | Graded.Refusal.Refused reason) ->
      claim.abandoned <- true;
      claim.report (reason ^ "; live MCP attachment is disabled")

let claim ?(interval = 1.) ?(report = ignore) ?endpoint ?buffers ~root ~build ~unsaved session =
  if not (Float.is_finite interval) || interval <= 0. then invalid_arg "claim interval must be positive";
  let claim = {listener = None; abandoned = false; waited = false; next = Deadline.after 0.; interval; report;
               attempt = (fun () -> listen ?endpoint ?buffers ~root ~build ~unsaved session)} in
  try_claim claim;
  claim

let pursue claim =
  let settled () = claim.abandoned || Option.is_some claim.listener in
  if settled () then None
  else (
    if Deadline.expired claim.next then try_claim claim;
    if settled () then None else Some (Deadline.remaining claim.next))

let claimed claim = claim.listener

let abandon claim =
  claim.abandoned <- true;
  Option.iter stop claim.listener

type attachment = Attached of Unix.file_descr | Refused of string | Unavailable of string | Absent

(* Only an authority's capacity, or its responsiveness, can change while it
   runs: a refusal it marks for retry, and a handshake it did not complete,
   are transient. Any other refusal, as of another protocol, lasts until
   another authority replaces it. *)
let attach_to endpoint ~root ~build =
  match connect endpoint ~root with
  | exception (Failure reason | Graded.Kernel.Refused reason | Graded.Refusal.Refused reason) -> Refused reason
  | exception Unix.Unix_error (error, _, _) -> Unavailable ("the research socket cannot be reached: " ^ Unix.error_message error)
  | None -> Absent
  | Some fd ->
      (* Cover encoding, parsing and result allocation immediately after the
         descriptor arrives. Only an already constructed Attached transfers it. *)
      (* Anything but one of the recognised answers leaves the endpoint unavailable. *)
      (match
         (Domain.DLS.get For_test.hook) For_test.Attach_connected;
         let answer = try
             send_line fd ["graded", J.String "attach"; "protocol", J.integer protocol; "build", J.String build];
             (Domain.DLS.get For_test.hook) For_test.Attach_sent;
             let answer = Option.bind (read_line fd) parse_line in
             (Domain.DLS.get For_test.hook) For_test.Attach_answered;
             answer
           with Unix.Unix_error _ -> None in
         match answer with
         | Some answer when text "graded" answer = Some "attached" && member "protocol" answer = Some (J.integer protocol) -> Attached fd
         | Some answer when text "graded" answer = Some "refused" ->
             let reason = Option.value ~default:("the " ^ description endpoint ^ " refused the attachment") (text "reason" answer) in
             if member "retry" answer = Some (J.Bool true) then Unavailable reason else Refused reason
         | Some answer when text "graded" answer = Some "attached" ->
             Refused (Printf.sprintf "the %s (build %s) does not speak bridge protocol %d" (description endpoint)
                        (Option.value ~default:"unknown" (text "build" answer)) protocol)
         | _ -> Unavailable ("the " ^ description endpoint ^ " did not complete the attachment handshake")
       with
       | Attached _ as accepted -> accepted
       | (Refused _ | Unavailable _ | Absent) as refused -> Unix.close fd; refused
       | exception error ->
           Unix.close fd;
           Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ()))

let attach ~root ~build = attach_to Editor ~root ~build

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
    | exception (Failure reason | Graded.Kernel.Refused reason | Graded.Refusal.Refused reason) -> Unknown reason
    | exception Unix.Unix_error (error, _, _) -> Unknown ("the research socket cannot be reached: " ^ Unix.error_message error)
    | None -> No_editor
    | Some fd when not editor -> Unix.close fd; No_editor
    | Some fd -> ask_buffers fd uris in
  let windows = match windows ~root with
    | pids -> List.map (fun pid -> match ask_window ~root pid uris with
        | buffers -> buffers
        | exception Unix.Unix_error (error, _, _) -> Unknown ("a window's buffer socket cannot be reached: " ^ Unix.error_message error))
        pids
    | exception (Failure reason | Sys_error reason) -> [Unknown reason] in
  (* Every editor must answer; the URIs any reports are unsaved. *)
  List.fold_left (fun merged buffers -> match merged, buffers with
      | Unknown _, _ -> merged
      | _, Unknown _ -> buffers
      | No_editor, other | other, No_editor -> other
      | Unsaved left, Unsaved right -> Unsaved (List.sort_uniq String.compare (left @ right)))
    asked windows

(* An answer to a buffers query may be long, so it is read in blocks until
   the editor closes the connection, within the transport's bound and the
   handshake's time. *)
let read_reply fd =
  let {Graded_wire.Limits.max_bytes; _} = Graded_wire.Limits.agent in
  let buffer = Buffer.create 4096 and block = Bytes.create 65536 in
  let deadline = Deadline.after handshake_seconds in
  let rec next () =
    if Buffer.length buffer > max_bytes || Deadline.expired deadline then None
    else match Unix.select [fd] [] [] (Deadline.remaining deadline) with
      | [], _, _ -> None
      | _ ->
          let count = Unix.read fd block 0 (Bytes.length block) in
          if count = 0 then Some (Buffer.contents buffer)
          else (Buffer.add_subbytes buffer block 0 count; next ())
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> next () in
  match try next () with Unix.Unix_error _ -> None with
  | Some line -> parse_line (String.trim line)
  | None -> None

(* Ask the process listening on [fd] for its open buffers, or why it gave none. *)
let ask_open fd =
  let answer = try send_line fd ["graded", J.String "buffers"]; read_reply fd with Unix.Unix_error _ -> None in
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
    | exception (Failure reason | Graded.Kernel.Refused reason | Graded.Refusal.Refused reason) -> [Error reason] in
  let asked = if editor then reached (fun () -> connect Editor ~root) else [] in
  let window pid () =
    let fd = Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
    match Unix.connect fd (Unix.ADDR_UNIX (window_path ~root pid)) with
    | () -> Some fd
    | exception Unix.Unix_error ((Unix.ENOENT | Unix.ECONNREFUSED), _, _) -> Unix.close fd; None
    | exception error -> Unix.close fd; raise error in
  let windows = match windows ~root with
    | pids -> List.concat_map (fun pid -> reached (window pid)) pids
    | exception (Failure reason | Sys_error reason) -> [Error reason] in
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

(* Serving one agent: a router between the live authority, while one of the
   same build accepts the attachment, and a standalone service, created once
   it is first needed and kept to the end. The router follows the session's
   lifecycle, and the requests a bridge to the authority has not answered,
   so that if the authority goes away the session carries on in the
   standalone service, and once an authority accepts it again, it carries on
   there. A request naming a handle of the standalone service is served by
   it, wherever the others go. *)
type service = { session : Mcp_server.session; issued : string -> bool; marker : string;
                 empty : unit -> bool; close : unit -> unit }

type local = { state : Mcp_server.t; connection : Mcp_server.connection; service : service; mutable changed : bool }

exception Bridge_unavailable
exception Bridge_response_failed

type delivery = Pending | Sending | Failing | Settled

type pending = {
  serial : int;
  id : J.t;
  method_ : string;
  line : string;
  key : string;
  failure : string;
  retained : int;
  mutable delivery : delivery;
}

type pending_owner = {
  mutable requests : (string, pending) Hashtbl.t;
  mutable sending : pending option;
}

type bridge = {
  fd : Unix.file_descr;
  control_fd : Unix.file_descr;
  mutable control_open : bool;
  ended : bool Atomic.t;
  endpoint : endpoint;
  mutable pending : (string, pending) Hashtbl.t;
  mutable terminal_take : (unit -> pending_owner) option;
  mutable sending : pending option;
  mutable wire_bytes : int;
  mutable retained_bytes : int;
  mutable reader : unit Domain.t option;
}

let pending_limit = 64 * 1024 * 1024
let string_retained text =
  let word = Sys.word_size / 8 in
  word + ((String.length text + 1 + word - 1) / word) * word

(* The ID under which a session's initialization is replayed to a service
   that joins it late, whose answer the client never sees. *)
let replayed_id = "graded-router:initialize"

let initialized_line = J.encode (J.Object ["jsonrpc", J.String "2.0"; "method", J.String "notifications/initialized"])

let rank = function Mcp_server.New -> 0 | Initializing -> 1 | Ready -> 2

(* Whether a substring occurs in a text. *)
let contains ~sub text =
  let n = String.length text and m = String.length sub in
  let rec matches i j = j = m || (text.[i + j] = sub.[j] && matches i (j + 1)) in
  let rec scan i = match String.index_from_opt text i sub.[0] with
    | Some i when i + m <= n -> matches i 0 || scan (i + 1)
    | _ -> false in
  m = 0 || scan 0

(* Every string within a value, such as a call's arguments. *)
(* Only text can satisfy the predicate. *)
let[@warning "-4"] rec exists_string predicate = function
  | J.String text -> predicate text
  | J.Array items -> List.exists (exists_string predicate) items
  | J.Object fields -> List.exists (fun (_, value) -> exists_string predicate value) fields
  | _ -> false

(* While the session has had an authority, a request needing a standalone
   service first waits this long for one to return, as a restarting editor's
   server does, polling this often. *)
let reappear_seconds = 5.
let reappear_poll = 0.1

(* An authority that could not take the session is asked again after a
   delay doubling from the first to the last. *)
let retry_first = 0.25
let retry_last = 10.

(* How long the end of the session waits for an attached authority to finish
   answering before closing its connection. *)
let finish_seconds = 10.

let serve_agent ?(attach_to_authority = true) ?(require_shared = false) ?(on_attached = ignore) ~root ~build ~standalone input output =
  (* Only lost protocol output ends the session; every other failure is
     confined to the request it concerns. *)
  let output_lost = Atomic.make false in
  let write =
    let write = Mcp_server.writer output in
    fun text -> try write text with error ->
      Atomic.set output_lost true;
      Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ()) in
  let send message = write (Mcp_server.encoded message) in
  let report reason = Graded.Stderr_line.print ("graded_mcp: " ^ reason) in
  (* Whether the client holds a list of the tools from the authority or
     service now serving it. A move to another authority, or to a standalone
     service, whose build may offer other tools, is announced, so that it
     lists them again. *)
  let listed = Atomic.make false in
  let list_changed () =
    if Atomic.exchange listed false then
      send (J.Object ["jsonrpc", J.String "2.0"; "method", J.String "notifications/tools/list_changed"]) in
  (* Why a standalone service, rather than a shared authority, serves the
     session, which that service's graded_status reports. *)
  let standalone_reason = Atomic.make (
      if attach_to_authority then "no shared research authority has been found for this root"
      else "this bridge was started not to attach to a shared research authority (--standalone)") in
  (* A single logical owner serializes routing and ordered fallback drains.
     The physical mutex protects only this ownership bit: callbacks and I/O
     execute after it has been released. At most the input coordinator and
     one bridge reader contend; no requests or callbacks are queued here. *)
  let mode_lock = Mutex.create () and route_changed = Condition.create () in
  let routing = ref false and terminal = Atomic.make false in
  let route_checkpoint = Domain.DLS.get For_test.hook in
  let try_route_locked () =
    if !routing then false else (routing := true; true) in
  let await_route_locked () =
    while !routing do Condition.wait route_changed mode_lock done;
    routing := true in
  let release_route_locked () =
    routing := false;
    Condition.broadcast route_changed in
  let release_route () = Mutex.protect mode_lock release_route_locked in
  let with_route_using waiting action =
    (* All callbacks, including the contention checkpoint, run unlocked.
       Allocation or cancellation before acquisition owns nothing. *)
    match
      if not (Mutex.protect mode_lock try_route_locked) then (
        waiting ();
        Mutex.protect mode_lock await_route_locked)
    with
    | () ->
        (* Mark terminal before releasing a faulted owner, so waiting input
           cannot start another authority callback during failure cleanup. *)
        (match action () with
         | value -> release_route (); value
         | exception error ->
             Atomic.set terminal true;
             release_route ();
             if Graded.Control_exception.is_control error then raise_notrace error
             else Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ()))
    | exception error ->
        Atomic.set terminal true;
        raise_notrace error in
  let note_route_wait () = route_checkpoint For_test.Route_waiting in
  let with_route action = with_route_using note_route_wait action in
  (* Finalizers use preallocated, non-callback acquisition. A failed wait
     observer cannot prevent mandatory descriptor/session retirement. *)
  let with_cleanup_route action = with_route_using ignore action in
  let bridge = ref None and local = ref None and retired = ref None in
  let cleanup_failed = ref false and cleanup_error = ref Exit in
  let remember error =
    if not !cleanup_failed || error == Sys.Break then (cleanup_failed := true; cleanup_error := error) in
  (* The authority last declined for good, by its socket's identity, the
     reason last reported, and when each endpoint that could not take the
     session may be asked again, with the delay that set it. Whether the
     session has found an authority since it last waited for one. *)
  let declined = ref [] and reported = ref [] and backoff = ref [] and authority_seen = ref false in
  (* What the router has learned of the session, guarded by [state_lock],
     which is taken within logical routing ownership when both are needed. *)
  let state_lock = Mutex.create () in
  let phase = ref Mcp_server.New and initialize = ref None and initialize_line = ref None
  and input_closed = ref false and arrivals = ref 0 in
  let key id = J.encode id in
  let advance to_ = Mutex.protect state_lock (fun () -> if rank to_ > rank !phase then phase := to_) in
  (* The client's initialize, under the ID whose answer no one sees. *)
  let replay_initialize () =
    (* Only an object can be replayed. *)
    match[@warning "-4"] Option.bind (Mutex.protect state_lock (fun () -> !initialize_line)) parse_line with
    | Some (J.Object fields) -> Some (J.encode (J.Object (("id", J.String replayed_id) :: List.remove_assoc "id" fields)))
    | _ -> None in
  let dispatch_local l line =
    l.changed <- true;
    Mcp_server.handle l.connection line in
  (* Called by the logical routing owner, without [mode_lock]. New standalone
     services inherit the session phase; existing services catch up to it. *)
  let ensure_local () =
    let l = match !local with
      | Some l -> l
      | None ->
          let service = standalone ~fallback:(fun () -> Atomic.get standalone_reason) in
          (match
             route_checkpoint For_test.Local_service_created;
             let state = Mcp_server.create ~phase:(Mutex.protect state_lock (fun () -> !phase)) ~load:service.session.load
                 ~version:build service.session.tools in
             route_checkpoint For_test.Local_state_created;
             (* Only the replayed reply is suppressed. *)
             let[@warning "-4"] send = function
               | J.Object fields when List.assoc_opt "id" fields = Some (J.String replayed_id) -> ()
               | message -> send message in
             let connection = Mcp_server.connect state send in
             (match
                route_checkpoint For_test.Local_connection_created;
                let l = {state; connection; service; changed = false} in
                let owned = Some l in
                route_checkpoint For_test.Local_before_publish;
                local := owned;
                l
              with
              | l -> l
              | exception error ->
                  (* No protocol call exists before publication. Retire the
                     idle transport before the session and authority. *)
                  (match Mcp_server.disconnect connection with
                   | () -> raise_notrace error
                   | exception cleanup -> if cleanup == Sys.Break then raise_notrace Sys.Break else raise_notrace error))
           with
           | l ->
               (* The published service is owned whatever reporting does. *)
               if attach_to_authority then (
                 try report ("continuing with a standalone research service, where any shared authority's handles are unknown, \
                              until an authority accepts the session: " ^ Atomic.get standalone_reason)
                 with Sys_error _ -> ());
               l
           | exception error ->
               let error = match service.session.finish () with
                 | () -> error | exception cleanup -> if cleanup == Sys.Break then Sys.Break else error in
               (match service.close () with
                | () -> Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ())
                | exception cleanup ->
                    if cleanup == Sys.Break then raise Sys.Break
                    else Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ()))) in
    let observed = Mutex.protect state_lock (fun () -> !phase) in
    if Mcp_server.phase l.state = New && observed <> New then Option.iter (dispatch_local l) (replay_initialize ());
    if Mcp_server.phase l.state = Initializing && observed = Ready then dispatch_local l initialized_line;
    l in
  (* Initialization, pings and notifications need no research service. While
     the session has none, they are answered here, so that none is created
     merely to begin a session. Shared-only mode refuses them as before. *)
  let lightweight line = not require_shared &&
    let fields = line_members ["id"; "method"] line in
    (* Only a notification or a handshake is served without an identity. *)
    match[@warning "-4"] List.assoc_opt "id" fields, List.assoc_opt "method" fields with
    | None, _ | _, Some (J.String ("initialize" | "ping")) -> true
    | _ -> false in
  let answer_lightly line =
    let state = Mcp_server.create ~phase:(Mutex.protect state_lock (fun () -> !phase)) ~version:build [] in
    (match Graded_wire.Limits.(parse agent) line with
     | message -> Option.iter send (Mcp_server.receive state message)
     | exception J.Error {message; _} -> send (Mcp_server.error J.Null (-32700) message));
    advance (Mcp_server.phase state) in
  let serve_locally line =
    if Option.is_none !local && lightweight line then answer_lightly line
    (* Only a request with an identifier gets an error. *)
    else if require_shared then (
      match List.assoc_opt "id" (line_members ["id"] line) with
      | Some (J.String _ | J.Number _ as id) ->
          send (Mcp_server.error id (-32001) ("A shared research authority is required, but " ^ Atomic.get standalone_reason
                                              ^ "; start graded_mcp --serve for this root or its language server. No standalone service was created."))
      | _ -> ())[@warning "-4"]
    else (
      let l = ensure_local () in
      dispatch_local l line;
      advance (Mcp_server.phase l.state)) in
  (* A request the standalone service cannot serve, as when it cannot be
     created, is answered with the reason, and routing continues: only lost
     protocol output, an interrupt or cancellation ends the session. *)
  let serve_confined line =
    match serve_locally line with
    | () -> ()
    | exception error when Graded.Control_exception.confined error && not (Atomic.get output_lost) ->
        let reason = Graded.Internal_error.describe error in
        (try report ("the standalone research service could not serve a request: " ^ reason) with Sys_error _ -> ());
        (* Only a request with an identifier gets an error. *)
        match[@warning "-4"] List.assoc_opt "id" (line_members ["id"] line) with
        | Some (J.String _ | J.Number _ as id) ->
            send (Mcp_server.error id (-32603) ("The standalone research service could not serve this request: " ^ reason))
        | _ -> () in
  let continuation = if require_shared then "standalone fallback is disabled; wait for a shared authority"
    else "research continues in a standalone service, where the departed authority's handles are unknown" in
  (* Whether a line names a handle the standalone service issued: its marker
     is looked for first, so that most lines are never built. *)
  let names_local line = match !local with
    | Some {service; _} when contains ~sub:service.marker line ->
        (match Option.bind (parse_line line) (member "params") with
         | Some params -> exists_string service.issued params
         | None -> false)
    | _ -> false in
  let remove_pending_locked b request =
    match Hashtbl.find_opt b.pending request.key with
    | Some current when current == request ->
        Hashtbl.remove b.pending request.key;
        b.wire_bytes <- b.wire_bytes - String.length request.line;
        b.retained_bytes <- b.retained_bytes - request.retained
    | _ -> () in
  let settle_pending b request =
    Mutex.protect state_lock (fun () ->
        (* A completed output cannot be sent again if later bookkeeping fails. *)
        request.delivery <- Settled;
        (match b.sending with Some current when current == request -> b.sending <- None | _ -> ());
        remove_pending_locked b request) in
  (* The logical owner drains in arrival order, without [mode_lock]. New input
     awaits that owner with [Condition.wait], releasing the mutex throughout.
     Snapshot allocation leaves the authoritative table intact until each
     individual pending request has been settled. *)
  let fall_back ?(checkpoint = Domain.DLS.get For_test.hook) reason =
    match !bridge with
    | None -> ()
    | (Some b as owned) ->
        bridge := None;
        retired := owned;
        (try Unix.shutdown b.control_fd Unix.SHUTDOWN_ALL with Unix.Unix_error _ -> ());
        checkpoint For_test.Bridge_retired;
        Atomic.set standalone_reason reason;
        report (reason ^ (if require_shared then "; waiting for a shared research authority; standalone fallback is disabled"
                  else "; the session continues with the next authority to accept it, or else in a standalone research service"));
        list_changed ();
        let unanswered = Mutex.protect state_lock (fun () ->
            Hashtbl.fold (fun _ request unanswered ->
                if request.delivery = Pending then request :: unanswered else unanswered) b.pending []) in
        List.iter (fun request ->
            let claimed = Mutex.protect state_lock (fun () ->
                if request.delivery = Pending then (request.delivery <- Failing; true) else false) in
            if claimed then (
              if request.method_ = "tools/call" then
                send (Mcp_server.error request.id (-32603)
                        ("This tool call's outcome is unknown: " ^ reason ^ " before it was answered; " ^ continuation))
              else (
                if request.method_ = "tools/list" then Atomic.set listed true;
                serve_confined request.line);
              settle_pending b request))
          (List.sort (fun a b -> Int.compare a.serial b.serial) unanswered) in
  (* Do not discard a request before its reply reaches the client. In-flight
     output remains explicitly owned if parsing, writing or bookkeeping fails. *)
  let observe_response b line =
    (* Only the replayed identifier is withheld. *)
    match[@warning "-4"] List.assoc_opt "id" (line_members ["id"] line) with
    | Some (J.String id) when id = replayed_id -> false
    | Some (J.String _ | J.Number _ as id) ->
        let id_key = key id in
        Mutex.protect state_lock (fun () ->
            match Hashtbl.find_opt b.pending id_key with
            | Some request when request.delivery = Pending ->
                let owned = Some request in
                b.sending <- owned;
                request.delivery <- Sending;
                (* Publish the phase before the client can observe initialize's
                   reply and immediately send its initialized notification. *)
                if !initialize = Some request.key && !phase = Mcp_server.New
                   && List.mem_assoc "result" (line_members ["result"] line) then phase := Mcp_server.Initializing;
                true
            | _ -> false)
    | _ -> true in
  let write_response b checkpoint line =
    checkpoint For_test.Bridge_before_response;
    if observe_response b line then (
      checkpoint For_test.Bridge_before_reply;
      write line;
      (* Mark success before any allocation or failpoint. The frozen fatal
         owner skips this response even if subsequent removal cannot finish. *)
      (match b.sending with
       | Some request ->
           request.delivery <- Settled;
           if request.method_ = "tools/list" then Atomic.set listed true;
           checkpoint For_test.Bridge_after_reply;
           settle_pending b request
       | None -> checkpoint For_test.Bridge_after_reply)) in
  let terminate_bridge b checkpoint =
    (* Stop wakes an idle-open stdin. The pending owner was allocated before
       spawning: detach tables and sending state before diagnostics or output. *)
    Atomic.set terminal true;
    let owner = with_cleanup_route (Option.get b.terminal_take) in
    (try Unix.shutdown b.control_fd Unix.SHUTDOWN_ALL with Unix.Unix_error _ -> ());
    let emit request = if request.delivery <> Settled then (
        checkpoint For_test.Bridge_before_failure_write;
        write request.failure;
        request.delivery <- Settled) in
    Option.iter emit owner.sending;
    Hashtbl.iter (fun _ request -> emit request) owner.requests;
    owner.sending <- None;
    Hashtbl.clear owner.requests in
  let read_bridge b checkpoint response_error () =
    match
      checkpoint For_test.Before_bridge_channel;
      Unix.in_channel_of_descr b.fd
    with
    | channel ->
        (match
           checkpoint For_test.Bridge_channel_opened;
           (try Mcp_server.read_lines channel (function
                | Mcp_server.Line line ->
                    (match write_response b checkpoint line with
                     | () -> ()
                     | exception (Sys_error _ | Unix.Unix_error _ as error) ->
                         (* Only authority input errors permit ordinary fallback.
                            A callback/output failure must terminate its owned
                            response; preserve the original error without an
                            allocating exception wrapper. *)
                         response_error := error;
                         raise_notrace Bridge_response_failed)
                | Mcp_server.Oversized -> ())
            with Sys_error _ | Unix.Unix_error _ -> ());
           with_route (fun () ->
               let current = match !bridge with Some current -> current == b | None -> false in
               if current && not (Mutex.protect state_lock (fun () -> !input_closed)) then
                 fall_back ~checkpoint ("the " ^ description b.endpoint ^ " closed the research connection"))
         with
         | () -> close_in_noerr channel
         | exception error -> close_in_noerr channel; raise_notrace error)
    | exception error -> Unix.close b.fd; raise_notrace error in
  let close_bridge_control b =
    if b.control_open then (b.control_open <- false; Unix.close b.control_fd) in
  let join_bridge b =
    match (match b.reader with None -> () | Some reader -> Domain.join reader) with
    | () -> b.reader <- None; close_bridge_control b
    | exception error ->
        b.reader <- None;
        close_bridge_control b;
        Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ()) in
  let close_local l =
    (match Mcp_server.disconnect l.connection with () -> () | exception error -> remember error);
    (match l.service.session.finish () with () -> () | exception error -> remember error);
    (match l.service.close () with () -> () | exception error -> remember error) in
  (* Only the input coordinator probes retirement. Owned dispatches
     invalidate its single probe without allocating a generation per message.
     Retirement callbacks and disconnect run outside routing ownership. *)
  let retirement_candidate_locked () = match !local, !bridge with
    | (Some l as owned), Some b when not (Atomic.get b.ended) && Mcp_server.idle l.connection ->
        l.changed <- false;
        Some (owned, l, b)
    | _ -> None in
  let retire_local () =
    match with_route retirement_candidate_locked with
    | None -> ()
    | Some (owned, l, b) ->
        if l.service.empty () then (
          let claimed = with_route (fun () ->
              match !local, !bridge with
              | Some current, Some active when current == l && active == b && not l.changed
                  && not (Atomic.get b.ended) && Mcp_server.idle l.connection ->
                  local := None;
                  owned
              | _ -> None) in
          match claimed with
          | None -> ()
          | Some l ->
              close_local l;
              if !cleanup_failed then raise !cleanup_error) in
  (* Prepare and spawn outside routing ownership. A child cannot read, close or
     fall back until its complete owner has been published. *)
  let open_bridge endpoint fd =
    match
      let observed = Mutex.protect state_lock (fun () -> !phase) in
      let catch_up = match observed, replay_initialize () with
        | New, _ -> []
        | Initializing, Some line -> [line]
        | Ready, Some line -> [line; initialized_line]
        | (Initializing | Ready), None -> [] in
      (try List.iter (fun line -> relay_all fd (line ^ "\n")) catch_up
       with Unix.Unix_error _ -> raise Bridge_unavailable);
      let control_fd = Unix.dup ~cloexec:true fd in
      (match
         let ended = Atomic.make false and decision = Atomic.make 0 and response_error = ref Exit in
         let empty_pending = Hashtbl.create 0 in
         let terminal_owner = {requests = empty_pending; sending = None} in
         let b = {fd; control_fd; control_open = true; endpoint; ended; pending = Hashtbl.create 16;
                  terminal_take = None; sending = None; wire_bytes = 0; retained_bytes = 0; reader = None} in
         let owned = Some b and checkpoint = Domain.DLS.get For_test.hook in
         (* Prepare both lock callbacks before spawning or publishing. Fatal
            ownership transfer itself allocates no closure, tuple or wrapper. *)
         let freeze_state_locked () =
           terminal_owner.requests <- b.pending;
           terminal_owner.sending <- b.sending;
           b.pending <- empty_pending;
           b.sending <- None;
           b.wire_bytes <- 0;
           b.retained_bytes <- 0;
           terminal_owner in
         let freeze_locked () =
           (match !bridge with Some current when current == b -> bridge := None; retired := owned | _ -> ());
           Mutex.protect state_lock freeze_state_locked in
         b.terminal_take <- Some freeze_locked;
         let run () =
           (* The allocation-free gate cannot lose ownership before the child
              either enters its descriptor guard or acknowledges an abort. *)
           match
             while Atomic.get decision = 0 do Domain.cpu_relax () done;
             if Atomic.get decision = 1 then read_bridge b checkpoint response_error ()
           with
           | () -> Atomic.set ended true
           | exception error ->
               let error = if error == Bridge_response_failed then !response_error else error in
               let error = match terminate_bridge b checkpoint with
                 | () -> error | exception cleanup -> if cleanup == Sys.Break then Sys.Break else error in
               Atomic.set ended true;
               if Graded.Control_exception.is_control error then raise_notrace error
               else Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ()) in
         checkpoint For_test.Before_bridge_spawn;
         let reader = Graded.Domain_budget.spawn run in
         (match
            checkpoint For_test.After_bridge_spawn;
            b.reader <- Some reader;
            with_route (fun () -> bridge := owned);
            Atomic.set decision 1;
            b
          with
          | b -> b
          | exception error ->
              Atomic.set decision 2;
              (match Domain.join reader with
               | () -> Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ())
               | exception join_error -> Printexc.raise_with_backtrace join_error (Printexc.get_raw_backtrace ())))
       with
       | b -> b
       | exception error -> Unix.close control_fd; Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ()))
    with
    | _ ->
        with_route (fun () -> declined := []; reported := []);
        on_attached endpoint;
        retire_local ();
        if with_route (fun () -> Option.is_some !local) then
          report ("a " ^ description endpoint ^ " accepted the session, so research continues there; handles of the standalone service remain usable")
    | exception Bridge_unavailable -> Unix.close fd
    | exception error -> Unix.close fd; Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ()) in
  let take_retired_locked () = let owned = !retired in retired := None; owned in
  (* A retired reader has been shut down, or has failed, and ends without
     routing ownership: join it at once, so that the next request can attach
     again instead of finding the previous reader still finishing. *)
  let reap () = match with_route take_retired_locked with
    | None -> () | Some b -> join_bridge b in
  (* Only one retired attachment is possible: reconnect after its reader has
     relinquished the previous descriptor. No handoff can grow a reader list. *)
  let available_locked () = not (Atomic.get terminal) && !bridge = None && !retired = None in
  let note endpoint reason =
    if List.assoc_opt endpoint !reported <> Some reason then (
      reported := (endpoint, reason) :: List.remove_assoc endpoint !reported;
      report ("not attaching to the " ^ description endpoint ^ " for this root: " ^ reason));
    Some reason in
  let forget endpoint =
    backoff := List.remove_assoc endpoint !backoff;
    reported := List.remove_assoc endpoint !reported in
  (* Why this endpoint does not serve the session, or [None] if none listens
     or it does. *)
  let attempt endpoint =
    let identity = match Unix.lstat (endpoint_path endpoint ~root) with
      | stat -> Some (Some (stat.st_dev, stat.st_ino))
      | exception Unix.Unix_error (Unix.ENOENT, _, _) -> None
      | exception (Failure _ | Unix.Unix_error _) -> Some None in
    let deferred () = match List.assoc_opt endpoint !backoff with
      | Some (until, _) -> not (Deadline.expired until)
      | None -> false in
    match identity with
    | None -> forget endpoint; None
    | Some identity when Option.is_some identity && List.assoc_opt endpoint !declined = Some identity ->
        List.assoc_opt endpoint !reported
    | Some _ when deferred () -> List.assoc_opt endpoint !reported
    | Some identity ->
        match attach_to endpoint ~root ~build with
        | Absent -> forget endpoint; None
        | Attached fd -> forget endpoint; authority_seen := true; open_bridge endpoint fd; list_changed (); None
        | Refused reason ->
            declined := (endpoint, identity) :: List.remove_assoc endpoint !declined;
            note endpoint reason
        | Unavailable reason ->
            let delay = match List.assoc_opt endpoint !backoff with
              | Some (_, delay) -> Float.min retry_last (2. *. delay)
              | None -> retry_first in
            backoff := (endpoint, (Deadline.after delay, delay)) :: List.remove_assoc endpoint !backoff;
            authority_seen := true;
            note endpoint (reason ^ "; it is asked again shortly") in
  let try_attach () =
    with_route (fun () -> match !bridge with
        | Some b when Atomic.get b.ended -> fall_back ("the " ^ description b.endpoint ^ " research reader stopped")
        | Some _ | None -> ());
    retire_local ();
    reap ();
    if attach_to_authority && with_route available_locked then (
      let editor = attempt Editor in
      let headless = if with_route available_locked then attempt Headless else None in
      if with_route (fun () -> Option.is_none !bridge) then
        Atomic.set standalone_reason (match editor, headless with
            | Some reason, _ | None, Some reason -> reason
            | None, None -> "no language server or shared headless research server serves this root")) in
  (* A request that would create a standalone service while the session has
     had an authority first gives one a few seconds to return, as across a
     restart of the editor's server. *)
  let await_authority () =
    let deadline = Deadline.after reappear_seconds in
    let absent () = not (Atomic.get terminal) && with_route (fun () -> Option.is_none !bridge) in
    if absent () then (
      report (Printf.sprintf "waiting up to %g s for a shared research authority before serving research here" reappear_seconds);
      while absent () && not (Deadline.expired deadline) do
        Unix.sleepf reappear_poll;
        try_attach ()
      done;
      if absent () then authority_seen := false) in
  (* Called by the logical routing owner, without [mode_lock]. A line that
     cannot reach the authority is served here. *)
  let forward b ?request line =
    try
      relay_all b.control_fd (line ^ "\n");
      (Domain.DLS.get For_test.hook) For_test.Bridge_forwarded
    with Unix.Unix_error (error, _, _) ->
      (* A failed write can have delivered a complete request, including an
         EOF-terminated JSON tail. Keep its pending owner: tool outcomes are
         unknown and must never be executed again by standalone fallback. *)
      fall_back (Printf.sprintf "the research connection to the %s broke (%s)" (description b.endpoint) (Unix.error_message error));
      if Option.is_none request then serve_confined line in
  let deliver fields line = if not (Atomic.get terminal) then (
    let[@warning "-4"] id = match List.assoc_opt "id" fields with Some (J.String _ | J.Number _ as id) -> Some id | _ -> None
    and method_ = match[@warning "-4"] List.assoc_opt "method" fields with Some (J.String name) -> Some name | _ -> None in
    match id, method_ with
    | None, Some "notifications/initialized" ->
        Mutex.protect state_lock (fun () -> if !phase = Mcp_server.Initializing then phase := Mcp_server.Ready);
        Option.iter (fun b -> forward b line) !bridge;
        Option.iter (fun l -> dispatch_local l line) !local
    | None, Some "notifications/cancelled" ->
        (* A cancelled request is answered by no one: the authority drops
           it, and a fallback must not answer it either. *)
        (* Only a string or number identifies the target. *)
        let[@warning "-4"] target = match Option.bind (List.assoc_opt "params" (line_members ["params"] line)) (member "requestId") with
          | Some (J.String _ | J.Number _ as target) -> Some (key target)
          | _ -> None in
        let bridged = match !bridge, target with
          | Some b, Some target -> Mutex.protect state_lock (fun () ->
              match Hashtbl.find_opt b.pending target with
              | None -> false
              | Some request -> request.delivery <- Settled; remove_pending_locked b request; true)
          | _ -> false in
        (match !bridge with
         | Some b when bridged -> (try relay_all b.control_fd (line ^ "\n") with Unix.Unix_error _ -> ())
         | _ -> Option.iter (fun l -> dispatch_local l line) !local)
    | _ ->
        if method_ = Some "initialize" && id <> None then
          Mutex.protect state_lock (fun () ->
              if !phase = Mcp_server.New then (initialize := Option.map key id; initialize_line := Some line));
        if names_local line then serve_confined line
        else (
          match !bridge with
          | None -> if method_ = Some "tools/list" && id <> None then Atomic.set listed true; serve_confined line
          | Some b ->
              let request = match id, method_ with
                | Some id, Some method_ ->
                    let id_key = key id in
                    (* Prepared now: a failed bridge reader ends the session
                       without allocating its requests' answers. *)
                    let explanation = if method_ = "tools/call" then "this tool call was answered, so its outcome is unknown"
                      else "this request was answered" in
                    let failure = Mcp_server.encoded (Mcp_server.error id (-32603)
                        ("The research bridge to the " ^ description b.endpoint ^ " failed before " ^ explanation
                         ^ "; the bridge session ends")) in
                    let retained = string_retained line + string_retained id_key + string_retained failure
                      + string_retained method_ + J.retained_bytes ~max_bytes:pending_limit id + 24 * (Sys.word_size / 8) in
                    Mutex.protect state_lock (fun () ->
                        if Hashtbl.length b.pending >= Graded.Domain_budget.queued_calls
                           || String.length line > pending_limit - b.wire_bytes
                           || retained > pending_limit - b.retained_bytes || Hashtbl.mem b.pending id_key then None
                        else (
                          if !arrivals = max_int then invalid_arg "relay request serial exhausted";
                          incr arrivals;
                          let pending = {serial = !arrivals; id; method_; line; key = id_key; failure; retained; delivery = Pending} in
                          let owned = Some pending in
                          Hashtbl.add b.pending id_key pending;
                          b.wire_bytes <- b.wire_bytes + String.length line;
                          b.retained_bytes <- b.retained_bytes + retained;
                          owned))
                | _ -> None in
              match id, method_, request with
              | Some id, Some _, None ->
                  send (Mcp_server.error id (-32000) "the attachment's pending request budget is full or its ID is already pending; wait for its replies")
              | _ -> forward b ?request:(Option.map (fun request -> request.id) request) line)) in

  let mark_closed_locked () = input_closed := true in
  let take_bridge_locked () = match !bridge with
    | Some _ as owned -> bridge := None; owned
    | None -> let owned = !retired in retired := None; owned in
  let take_local_locked () = let owned = !local in local := None; owned in
  (* The authority's remaining answers reach the client while it finishes,
     within [finish_seconds]; then its connection is closed regardless. *)
  let rec finish_readers () = match with_cleanup_route take_bridge_locked with
    | None -> ()
    | Some b ->
        (match Unix.shutdown b.control_fd Unix.SHUTDOWN_SEND with
         | () -> () | exception Unix.Unix_error _ -> () | exception error -> remember error);
        let deadline = Deadline.after finish_seconds in
        while not (Atomic.get b.ended) && not (Deadline.expired deadline) do Unix.sleepf 0.005 done;
        if not (Atomic.get b.ended) then (
          match Unix.shutdown b.control_fd Unix.SHUTDOWN_ALL with
          | () -> () | exception Unix.Unix_error _ -> () | exception error -> remember error);
        (match join_bridge b with () -> () | exception error -> remember error);
        finish_readers () in
  let finish () =
    Mutex.protect state_lock mark_closed_locked;
    finish_readers ();
    (match with_cleanup_route take_local_locked with
     | None -> ()
     | Some l -> close_local l);
    if !cleanup_failed then raise !cleanup_error in
  let action () =
    Mcp_server.read_lines ~stopped:(fun () -> Atomic.get terminal) input (function
      | Mcp_server.Oversized ->
          with_route (fun () -> send (Mcp_server.error J.Null (-32700) "Message exceeds 16 MiB"))
      | Mcp_server.Line line ->
          let fields = line_members ["id"; "method"] line in
          (* Only these two messages are notifications here. *)
          let[@warning "-4"] notification = match List.assoc_opt "id" fields, List.assoc_opt "method" fields with
            | Some (J.String _ | J.Number _), _ -> false
            | _, Some (J.String ("notifications/initialized" | "notifications/cancelled")) -> true
            | _ -> false in
          if not notification && with_route (fun () -> not (Atomic.get terminal) && not (names_local line)) then (
            try_attach ();
            let[@warning "-4"] request = match List.assoc_opt "id" fields with Some (J.String _ | J.Number _) -> true | _ -> false in
            if !authority_seen && request && not (lightweight line)
               && with_route (fun () -> Option.is_none !bridge && Option.is_none !local) then await_authority ());
          with_route (fun () -> deliver fields line)) in
  match action () with
  | () -> finish ()
  | exception error ->
      (match finish () with
       | () -> Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ())
       | exception cleanup ->
           if cleanup == Sys.Break then raise Sys.Break
           else Printexc.raise_with_backtrace error (Printexc.get_raw_backtrace ()))
