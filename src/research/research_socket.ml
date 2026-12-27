[@@@warning "+4"]

(** The per-user socket that attaches MCP clients to the live editor
    authority; see the interface. *)
module J = Graded_wire.Json
open Research_wire
open Research_endpoint
open Research_buffers

exception Occupied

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

(* How long closing the listener awaits the sessions it serves, which are
   cancelled and joined, within {!Mcp_server.disconnect_seconds} and the
   time a client is given to read its last answers. *)
let close_seconds = Mcp_server.disconnect_seconds +. Mcp_transport.drain_seconds +. 5.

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

let listen ?(wait = 0.) ?(endpoint = Editor) ?(buffers = no_buffers) ?marker ~root ~build ~unsaved session =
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
        | Some query when text "graded" query = Some "unsaved" -> answer_unsaved unsaved client.fd query; None
        | Some query when text "graded" query = Some "buffers" -> answer_buffers buffers client.fd; None
        | Some hello when text "graded" hello = Some "attach" ->
            let theirs = Option.value ~default:"unknown" (text "build" hello) in
            let peer = {build = theirs; allow_build_mismatch = member "allowBuildMismatch" hello = Some (J.Bool true)} in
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
             | None ->
                 send_line client.fd (["graded", J.String "attached"; "protocol", J.integer protocol; "build", J.String build]
                                      @ Option.fold ~none:[] ~some:(fun marker -> ["handleMarker", J.String marker]) marker);
                 Some peer
             | Some (retry, reason) -> send_line client.fd (refusal ~build ~retry reason); None)
        | _ -> None in
      (* Static exception frames cover ownership immediately, including all setup
         allocations after acquiring a channel or a session. Mark completion before
         diagnostic rendering so an exhausted logger cannot strand a client. *)
      let serve client () =
        match
            (match Unix.in_channel_of_descr client.fd with
             | input ->
                 (match
                    checkpoint For_test.Input_opened;
                    match attach client with
                    | None -> ()
                    | Some peer -> (
                      let fd = Unix.dup ~cloexec:true client.fd in
                      match Unix.out_channel_of_descr fd with
                      | output ->
                          (match
                             checkpoint For_test.Output_opened;
                             let owned : Mcp_server.session = session peer in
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
          Mcp_transport.write_all ~seconds:0.2 fd (J.encode (J.Object (refusal ~build ~retry:true reason)) ^ "\n");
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
      (* Every client is given [close_seconds] together to end; one that has
         not is left to end on its own domain, reported, rather than holding
         the shutdown of the process for as long as its operation ignores its
         cancellation. *)
      let join_clients () =
        let deadline = Deadline.after close_seconds in
        for index = 0 to Array.length clients - 1 do
          match clients.(index) with
          | None -> ()
          | Some client ->
              clients.(index) <- None;
              while not (Atomic.get client.done_) && not (Deadline.expired deadline) do Unix.sleepf 0.005 done;
              if Atomic.get client.done_ then
                (try join client; checkpoint For_test.Client_joined with error -> remember error)
              else (
                (try Unix.close client.control_fd with Unix.Unix_error _ -> ());
                (try Graded.Stderr_line.print (Printf.sprintf
                   "%s: an agent connection did not end within %g s of the listener closing and is left to end on its own"
                   program close_seconds)
                 with _ -> ()))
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
  | exception Graded.Refusal.Refused {reason; _} ->
      claim.abandoned <- true;
      claim.report (reason ^ "; live MCP attachment is disabled")

let claim ?(interval = 1.) ?(report = ignore) ?endpoint ?buffers ?marker ~root ~build ~unsaved session =
  if not (Float.is_finite interval) || interval <= 0. then invalid_arg "claim interval must be positive";
  let claim = {listener = None; abandoned = false; waited = false; next = Deadline.after 0.; interval; report;
               attempt = (fun () -> listen ?endpoint ?buffers ?marker ~root ~build ~unsaved session)} in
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

type attachment = Attached of {descriptor : Unix.file_descr; build : string; marker : string option}
  | Refused of string | Unavailable of string | Absent

(* Only an authority's capacity, or its responsiveness, can change while it
   runs: a refusal it marks for retry, and a handshake it did not complete,
   are transient. Any other refusal, as of another protocol, lasts until
   another authority replaces it. *)
let attach_to ?(allow_build_mismatch = false) endpoint ~root ~build =
  match connect endpoint ~root with
  | exception Graded.Refusal.Refused {reason; _} -> Refused reason
  | exception Unix.Unix_error (error, _, _) -> Unavailable ("the research socket cannot be reached: " ^ Unix.error_message error)
  | None -> Absent
  | Some fd ->
      (* Cover encoding, parsing and result allocation immediately after the
         descriptor arrives. Only an already constructed Attached transfers it. *)
      (* Anything but one of the recognised answers leaves the endpoint unavailable. *)
      (match
         (Domain.DLS.get For_test.hook) For_test.Attach_connected;
         let answer = try
             send_line fd (["graded", J.String "attach"; "protocol", J.integer protocol; "build", J.String build]
                           @ if allow_build_mismatch then ["allowBuildMismatch", J.Bool true] else []);
             (Domain.DLS.get For_test.hook) For_test.Attach_sent;
             let answer = Option.bind (read_line fd) parse_line in
             (Domain.DLS.get For_test.hook) For_test.Attach_answered;
             answer
           with Unix.Unix_error _ -> None in
         match answer with
         | Some answer when text "graded" answer = Some "attached" && member "protocol" answer = Some (J.integer protocol) ->
             Attached {descriptor = fd; build = Option.value ~default:"unknown" (text "build" answer);
                       marker = Option.bind (text "handleMarker" answer) (fun marker -> if marker = "" then None else Some marker)}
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
