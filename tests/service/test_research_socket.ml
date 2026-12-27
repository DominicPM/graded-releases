(** Accepted socket ownership: even a failure immediately after channel or
    session construction must retire the session and release both descriptors. *)
open Graded_research
open Check
module J = Graded_wire.Json

let descriptors () =
  let path = if Sys.file_exists "/proc/self/fd" then "/proc/self/fd" else "/dev/fd" in
  Array.length (Sys.readdir path)

let drain fd =
  let bytes = Bytes.create 4096 and deadline = patient_deadline () in
  let rec next () =
    if Deadline.expired deadline then failwith "the accepted connection was never retired";
    let ready, _, _ = Unix.select [fd] [] [] 0.02 in
    if ready = [] then next () else
      match Unix.read fd bytes 0 (Bytes.length bytes) with
      | 0 -> ()
      | _ -> next ()
      | exception Unix.Unix_error ((Unix.ECONNRESET | Unix.EPIPE), _, _) -> () in
  next ()

let send fd text =
  try Mcp_transport.write_all fd text with Unix.Unix_error ((Unix.EPIPE | Unix.ECONNRESET), _, _) -> ()

(* One real relay connection over a socketpair, or with its replies through
   a pipe, as an agent's standard output is; the authority side remains the
   normal private Unix listener. Replies are read with bounded waits. *)
type relay = {fd : Unix.file_descr; replies : Unix.file_descr; mutable replies_open : bool;
              worker : exn option Domain.t; mutable serial : int;
              chunk : bytes; mutable offset : int; mutable count : int; mutable stopped : bool; ended : bool Atomic.t;
              mutable notices : string list}

let relay_with ?(piped = false) ?require_build_match ~root ~build ?(checkpoint = ignore) standalone =
  let router_fd, fd = Unix.socketpair ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
  let input = Unix.in_channel_of_descr router_fd in
  let replies, output =
    if piped then (let replies, output = Unix.pipe ~cloexec:true () in replies, output)
    else fd, Unix.dup ~cloexec:true router_fd in
  let output = Unix.out_channel_of_descr output in
  let ended = Atomic.make false in
  let worker = Graded.Domain_budget.spawn (fun () ->
      match Research_endpoint.For_test.with_checkpoint checkpoint (fun () ->
          Research_bridge.serve_agent ?require_build_match ~root ~build ~standalone input output) with
      | () -> close_in_noerr input; close_out_noerr output; Atomic.set ended true; None
      | exception error -> close_in_noerr input; close_out_noerr output; Atomic.set ended true; Some error) in
  {fd; replies; replies_open = true; worker; serial = 0; chunk = Bytes.create 4096; offset = 0; count = 0; stopped = false; ended; notices = []}

let relay ?piped ~root ~build ?checkpoint standalone = relay_with ?piped ~root ~build ?checkpoint (fun ~fallback:_ -> standalone ())

(* A message that answers nothing is a notification: kept for the test to
   inspect, and not part of the replies a test reads. *)
let note_notification client value =
  match[@warning "-4"] J.member_opt "id" value, J.member_opt "method" value with
  | None, Some (J.String method_) -> client.notices <- method_ :: client.notices; true
  | _ -> false

let rec relay_line client =
  let value = relay_message client in
  if note_notification client value then relay_line client else value

and relay_message client =
  let buffer = Buffer.create 256 and deadline = patient_deadline () in
  let rec next () =
    if client.offset = client.count then (
      if Deadline.expired deadline then failwith "the relay stopped answering";
      let ready, _, _ = Unix.select [client.replies] [] [] 0.02 in
      if ready <> [] then (
        client.count <- Unix.read client.replies client.chunk 0 (Bytes.length client.chunk);
        client.offset <- 0;
        if client.count = 0 then failwith "the relay closed before replying");
      next ())
    else (
      let byte = Bytes.get client.chunk client.offset in
      client.offset <- client.offset + 1;
      if byte = '\n' then J.parse (Buffer.contents buffer)
      else (Buffer.add_char buffer byte; next ())) in
  next ()

(* Observe terminal EOF without shutting down the client write half. This
   distinguishes reader failure cleanup from ordinary stdin-EOF cleanup. *)
let relay_until_eof client =
  let buffer = Buffer.create 256 and answers = ref [] and deadline = patient_deadline () in
  let rec next () =
    if client.offset < client.count then (
      let byte = Bytes.get client.chunk client.offset in
      client.offset <- client.offset + 1;
      if byte = '\n' then (
        let value = J.parse (Buffer.contents buffer) in
        if not (note_notification client value) then answers := value :: !answers;
        Buffer.clear buffer)
      else Buffer.add_char buffer byte;
      next ())
    else (
      if Deadline.expired deadline then failwith "fatal reader left idle-open stdin waiting forever";
      let ready, _, _ = Unix.select [client.replies] [] [] 0.02 in
      if ready = [] then next () else (
        client.count <- Unix.read client.replies client.chunk 0 (Bytes.length client.chunk);
        client.offset <- 0;
        if client.count = 0 then (
          check "fatal relay emits only complete response lines" (Buffer.length buffer = 0);
          List.rev !answers)
        else next ())) in
  next ()

let relay_request client method_ params =
  client.serial <- client.serial + 1;
  let id = J.integer client.serial in
  send client.fd (J.encode (J.Object ["jsonrpc", J.String "2.0"; "id", id; "method", J.String method_; "params", params]) ^ "\n");
  let rec receive () = let value = relay_line client in
    if J.member_opt "id" value = Some id then value else receive () in
  receive ()

let initialize_relay client =
  ignore (relay_request client "initialize" (J.Object ["protocolVersion", J.String "2025-06-18";
      "capabilities", J.Object []; "clientInfo", J.Object ["name", J.String "retirement"; "version", J.String "1"]]));
  send client.fd "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}\n"

let stop_relay client =
  if client.stopped then None else (
    client.stopped <- true;
    (try Unix.shutdown client.fd Unix.SHUTDOWN_SEND with Unix.Unix_error _ -> ());
    if client.replies_open then drain client.replies;
    if client.replies_open && client.replies != client.fd then Unix.close client.replies;
    client.replies_open <- false;
    Unix.close client.fd;
    Domain.join client.worker)

(* A matching authority that answers the session's initialize, then accepts
   its initialized notification and exactly two requests without answering
   them. Removing its listener before closing the accepted stream prevents
   reconnect from obscuring ordered source-authoritative fallback. *)
type silent_authority = {received : bool Atomic.t; release : bool Atomic.t; stopped : bool Atomic.t;
                         failed : exn option Atomic.t; domain : unit Domain.t}

let silent_authority ~root ~build =
  let path = Research_endpoint.path ~root in
  let listener = Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
  Unix.bind listener (Unix.ADDR_UNIX path);
  Unix.listen listener 1;
  let received = Atomic.make false and release = Atomic.make false and stopped = Atomic.make false
  and failed = Atomic.make None in
  let listening = ref true and published = ref true in
  let close_listener () = if !listening then (listening := false; Unix.close listener) in
  let remove_path () = if !published then (published := false; Unix.unlink path) in
  let domain = Graded.Domain_budget.spawn (fun () ->
      try
      Unix.set_nonblock listener;
      let deadline = patient_deadline () in
      let rec accept () =
        if Atomic.get release then raise Exit;
        if Deadline.expired deadline then failwith "the relay never attached to the silent authority";
        let ready, _, _ = Unix.select [listener] [] [] 0.02 in
        if ready = [] then accept () else Unix.accept ~cloexec:true listener in
      let fd, _ = accept () in
      (* BSD systems give an accepted socket its listener's flags. *)
      Unix.clear_nonblock fd;
      close_listener ();
      remove_path ();
      let input = Unix.in_channel_of_descr fd in
      Fun.protect ~finally:(fun () -> close_in_noerr input) (fun () ->
          ignore (input_line input);
          send fd (J.encode (J.Object ["graded", J.String "attached"; "protocol", J.integer Research_wire.protocol;
                                       "build", J.String build]) ^ "\n");
          (* The bounded writer sets descriptor flags. This single-owner fake
             authority has no writer left active while it reads its requests. *)
          Unix.clear_nonblock fd;
          let initialize = J.parse (input_line input) in
          send fd (J.encode (J.Object ["jsonrpc", J.String "2.0"; "id", J.member "id" initialize;
                                       "result", J.Object ["protocolVersion", J.String "2025-06-18"]]) ^ "\n");
          Unix.clear_nonblock fd;
          ignore (input_line input);
          ignore (input_line input);
          ignore (input_line input);
          Atomic.set received true;
          let deadline = patient_deadline () in
          while not (Atomic.get release) do
            if Deadline.expired deadline then failwith "the silent authority was never released";
            Unix.sleepf 0.001
          done)
      with error ->
        (try close_listener () with Unix.Unix_error _ -> ());
        (try remove_path () with Unix.Unix_error (Unix.ENOENT, _, _) -> ());
        if error != Exit then Atomic.set failed (Some error)) in
  {received; release; stopped; failed; domain}

let await_silent authority message =
  let deadline = patient_deadline () in
  while not (Atomic.get authority.received) do
    (match Atomic.get authority.failed with Some error -> raise error | None -> ());
    if Deadline.expired deadline then failwith message;
    Unix.sleepf 0.001
  done

let stop_silent authority =
  Atomic.set authority.release true;
  if not (Atomic.exchange authority.stopped true) then Domain.join authority.domain

(* Two requests the silent authority leaves unanswered: the first needs a
   standalone service when replayed, and the second is then served there. *)
(* The stable code of a refused request, in the shape a tool's failure has:
   a failed tool result's value, or a JSON-RPC error's data. *)
let failure_code answer =
  let value = match J.member_opt "error" answer, J.member_opt "result" answer with
    | Some error, _ -> J.member_opt "data" error
    | None, Some result when J.member_opt "isError" result = Some (J.Bool true) -> J.member_opt "structuredContent" result
    | None, (Some _ | None) -> None in
  match Option.bind value (J.member_opt "code") with
  | Some (J.String code) -> Some code
  | Some _ | None -> None

let unanswered_requests client =
  send client.fd "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"tools/list\",\"params\":{}}\n";
  send client.fd "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"ping\",\"params\":{}}\n";
  client.serial <- 3

let await flag message =
  let deadline = patient_deadline () in
  while not (Atomic.get flag) do
    if Deadline.expired deadline then failwith message;
    Unix.sleepf 0.001
  done

(* One handshake line from a connected descriptor. *)
let answer_line fd =
  let buffer = Buffer.create 128 and byte = Bytes.create 1 and deadline = patient_deadline () in
  let rec next () =
    if Deadline.expired deadline then failwith "the handshake was never answered";
    let ready, _, _ = Unix.select [fd] [] [] 0.02 in
    if ready = [] then next ()
    else match Unix.read fd byte 0 1 with
      | 0 -> failwith "the handshake connection closed unanswered"
      | _ when Bytes.get byte 0 = '\n' -> J.parse (Buffer.contents buffer)
      | _ -> Buffer.add_char buffer (Bytes.get byte 0); next ()
      | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK), _, _) -> next () in
  next ()

(* A raw handshake with the root's editor socket, and its answer. *)
let handshake ~root fields =
  let fd = Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
  Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
      Unix.connect fd (Unix.ADDR_UNIX (Research_endpoint.path ~root));
      send fd (J.encode (J.Object fields) ^ "\n");
      answer_line fd)

(* A stand-in authority at the root's editor socket that reads one
   handshake and answers it with a fixed line, or closes unanswered. *)
let scripted_authority ~root answer =
  let path = Research_endpoint.path ~root in
  let listener = Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
  Unix.bind listener (Unix.ADDR_UNIX path);
  Unix.listen listener 1;
  Graded.Domain_budget.spawn (fun () ->
      Fun.protect ~finally:(fun () -> Unix.close listener; Unix.unlink path) (fun () ->
          let ready, _, _ = Unix.select [listener] [] [] 30. in
          if ready <> [] then (
            let fd, _ = Unix.accept ~cloexec:true listener in
            Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
                ignore (answer_line fd);
                Option.iter (fun line -> send fd (J.encode line ^ "\n")) answer))))

let () =
  private_sockets ();
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
  reporting ~permitted:["the protocol output is closed: "; "the research connection to the language server broke";
                        "the language server closed the research connection"; "a language server accepted the session"]
            ["graded_lsp: an agent connection failed: "; "graded_lsp: cannot serve an agent connection: ";
             "graded_lsp: cannot poll an agent connection: "; "graded_mcp: attached to the language server, which is build ";
             "graded_mcp: continuing with a standalone research service";
             "graded_mcp: not attaching to the language server for this root: ";
             "graded_mcp: the standalone research service could not serve a request: ";
             "graded_mcp: waiting up to 5 s for a shared research authority"] (fun () ->
  run "attachment and buffer-query faults release descriptors before propagating" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-attachment-ownership-" and build = "attachment" in
      let faults = [Out_of_memory; Stack_overflow; Graded.Search_control.Cancelled; Failure "attachment fault"; Sys.Break] in
      let phases = [Research_endpoint.For_test.Attach_connected; Attach_sent; Attach_answered; Buffers_connected; Buffers_sent; Buffers_answered] in
      let sources = Weak.create 30 and before = descriptors () in
      let session _peer = {Mcp_server.tools = []; load = (fun () -> J.Object []); finish = ignore} in
      let server = S.listen ~root ~build ~unsaved:(fun uris -> uris) session in
      Fun.protect ~finally:(fun () -> S.close server) (fun () ->
          let idle = descriptors () in
          let settled () =
            let deadline = patient_deadline () in
            while descriptors () <> idle do
              if Deadline.expired deadline then failwith "an attachment fault leaked a descriptor";
              Unix.sleepf 0.002
            done in
          List.iteri (fun p phase -> List.iteri (fun e fault ->
              let index = 5 * p + e in
              let exercise () =
                let source = Graded.Source.make ~uri:"memory:///attachment-request" ~version:index (String.make 65536 'a') in
                Weak.set sources index (Some source);
                let checkpoint current =
                  ignore (Sys.opaque_identity source);
                  if phase = current then raise fault in
                Research_endpoint.For_test.with_checkpoint checkpoint (fun () ->
                    match phase with
                    | Research_endpoint.For_test.Attach_connected | Attach_sent | Attach_answered ->
                        (match S.attach ~root ~build with
                         | S.Attached {descriptor = fd; _} -> Unix.close fd
                         | _ -> failwith "the fixture authority unexpectedly refused")
                    | _ -> ignore (Research_buffers.unsaved ~root ["file:///buffer.grd"])) in
              check "handshake faults preserve the exact control or foreign exception"
                (match exercise () with () -> false | exception error -> error == fault);
              settled ()) faults) phases;
          check "ordinary buffer query results are unchanged"
            (Research_buffers.unsaved ~root ["file:///buffer.grd"] = Research_buffers.Unsaved ["file:///buffer.grd"]);
          settled ();
          check "a bridge of another build speaking the same protocol attaches"
            (match S.attach ~root ~build:"different" with
             | S.Attached {descriptor = fd; _} -> Unix.close fd; true
             | S.Refused _ | S.Unavailable _ | S.Absent -> false);
          settled ();
          Gc.full_major (); Gc.full_major ();
          for index = 0 to Weak.length sources - 1 do
            check "failed attachment owns no retired callback source graph" (not (Weak.check sources index))
          done);
      check "attachment fault matrix restores all descriptors after listener close" (descriptors () = before));

  run "a buffer query asks every window of the folder, and removes those of ended servers" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-windows-" in
      let window pid = Filename.concat (Filename.dirname (Research_endpoint.path ~root))
          (Printf.sprintf "%s.window-%d.sock" (Digest.to_hex (Digest.string (Unix.realpath root))) pid) in
      let session _peer = {Mcp_server.tools = []; load = (fun () -> J.Object []); finish = ignore} in
      check "without editors nothing answers" (Research_buffers.unsaved ~root ["file:///a.grd"] = Research_buffers.No_editor);
      (* This process's own window is never asked. *)
      let own = Research_buffers.open_window ~root ~unsaved:(fun uris -> uris) () in
      Fun.protect ~finally:(fun () -> Research_buffers.close_window own) (fun () ->
          check "a process does not ask its own window" (Research_buffers.unsaved ~root ["file:///a.grd"] = Research_buffers.No_editor);
          (* Join the asker without servicing any work on the server's
             calling domain. Only the window's own domain can reply. *)
          let asker = Domain.spawn (fun () ->
              let fd = Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
              Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
                  Unix.connect fd (Unix.ADDR_UNIX (window (Unix.getpid ())));
                  send fd "{\"graded\":\"unsaved\",\"uris\":[\"file:///a.grd\"]}\n";
                  answer_line fd)) in
          check "the window's own domain answers while the caller waits"
            (contains (J.encode (Domain.join asker)) "file:///a.grd"));
      (* A window of another live process, standing in for a second editor
         window, which waits while the first holds the editor endpoint. *)
      let other = window 1 in
      let listener = Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
      Unix.bind listener (Unix.ADDR_UNIX other);
      Unix.listen listener 4;
      let served = Domain.spawn (fun () ->
          let ready, _, _ = Unix.select [listener] [] [] 30. in
          if ready <> [] then (
            let fd, _ = Unix.accept ~cloexec:true listener in
            Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
                let buffer = Bytes.create 4096 in
                ignore (Unix.read fd buffer 0 4096);
                send fd "{\"graded\":\"unsaved\",\"uris\":[\"file:///b.grd\"]}\n"))) in
      let server = S.listen ~root ~build:"windows" ~unsaved:(fun uris -> List.filter (( = ) "file:///a.grd") uris) session in
      Fun.protect ~finally:(fun () -> S.close server; Unix.close listener; (try Unix.unlink other with Unix.Unix_error _ -> ())) (fun () ->
          check_eq "the editor and the other window each report their unsaved buffers"
            ~show:(function Research_buffers.Unsaved uris -> String.concat " " uris | Research_buffers.No_editor -> "none" | Research_buffers.Unknown reason -> reason)
            (Research_buffers.Unsaved ["file:///a.grd"; "file:///b.grd"]) (Research_buffers.unsaved ~root ["file:///a.grd"; "file:///b.grd"]);
          Domain.join served);
      (* A window whose process is alive but does not answer, as one
         stopped, is waited for 10 s; the application is then refused. *)
      let stalled = Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
      Unix.bind stalled (Unix.ADDR_UNIX other);
      Unix.listen stalled 4;
      Fun.protect ~finally:(fun () -> Unix.close stalled; (try Unix.unlink other with Unix.Unix_error _ -> ())) (fun () ->
          let waited = Deadline.start () in
          let buffers = Research_buffers.unsaved ~root ["file:///a.grd"] in
          check "a window that does not answer is unknown, and only once the query's allowance has passed"
            ((match buffers with Research_buffers.Unknown _ -> true | Research_buffers.No_editor | Research_buffers.Unsaved _ -> false)
             && Deadline.elapsed waited >= Research_wire.handshake_seconds));
      (* The socket of a server that ended without removing it. *)
      let ended = Unix.create_process "true" [|"true"|] Unix.stdin Unix.stdout Unix.stderr in
      ignore (Unix.waitpid [] ended);
      let stale = window ended in
      let socket = Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
      Unix.bind socket (Unix.ADDR_UNIX stale);
      Unix.close socket;
      check "an ended server's window is not counted" (Research_buffers.unsaved ~root ["file:///a.grd"] = Research_buffers.No_editor);
      check "and its socket is removed" (not (Sys.file_exists stale)));

  run "bridge handoff and reader setup faults close every descriptor and join their domains" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-bridge-ownership-" and build = "bridge" in
      let faults = [Out_of_memory; Stack_overflow; Graded.Search_control.Cancelled; Failure "bridge fault"; Sys.Break] in
      let phases = [Some Research_endpoint.For_test.Before_bridge_spawn; Some After_bridge_spawn; Some Before_bridge_channel; Some Bridge_channel_opened; None] in
      let sources = Weak.create 25 and before = descriptors () in
      let session _peer = {Mcp_server.tools = []; load = (fun () -> J.Object []); finish = ignore} in
      let server = S.listen ~root ~build ~unsaved:Fun.id session in
      Fun.protect ~finally:(fun () -> S.close server) (fun () ->
          let idle = descriptors () in
          let settled () =
            let deadline = patient_deadline () in
            while descriptors () <> idle do
              if Deadline.expired deadline then failwith "a bridge fault leaked a descriptor";
              Unix.sleepf 0.002
            done in
          List.iteri (fun p phase -> List.iteri (fun e fault ->
              let entered = Atomic.make 0 in
              let run () =
                let index = 5 * p + e in
                let source = Graded.Source.make ~uri:"memory:///bridge-owner" ~version:index (String.make 65536 'b') in
                Weak.set sources index (Some source);
                let checkpoint current =
                  ignore (Sys.opaque_identity source);
                  if current = Research_endpoint.For_test.Before_bridge_channel then Atomic.incr entered;
                  if Some current = phase then raise fault in
                let router_fd, client_fd = Unix.socketpair ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
                let input = Unix.in_channel_of_descr router_fd in
                let output = Unix.out_channel_of_descr (Unix.dup ~cloexec:true router_fd) in
                let worker = Graded.Domain_budget.spawn (fun () ->
                    match Research_endpoint.For_test.with_checkpoint checkpoint (fun () ->
                        Research_bridge.serve_agent ~require_shared:true ~root ~build ~on_attached:(fun _ ->
                            if phase = None then (
                              let deadline = patient_deadline () in
                              while Atomic.get entered = 0 do
                                if Deadline.expired deadline then failwith "the committed bridge reader never entered";
                                Unix.sleepf 0.001
                              done;
                              raise fault))
                          ~standalone:(fun ~fallback:_ -> failwith "shared-only fixture cannot create a local authority") input output) with
                    | () -> close_in_noerr input; close_out_noerr output; None
                    | exception error -> close_in_noerr input; close_out_noerr output; Some error) in
                Fun.protect ~finally:(fun () -> Unix.close client_fd) (fun () ->
                    send client_fd "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2025-06-18\",\"capabilities\":{},\"clientInfo\":{\"name\":\"bridge-test\",\"version\":\"1\"}}}\n";
                    (* A router that failed at once has already closed its end. *)
                    (try Unix.shutdown client_fd Unix.SHUTDOWN_SEND with Unix.Unix_error (Unix.ENOTCONN, _, _) -> ());
                    drain client_fd;
                    match Domain.join worker with Some error -> error == fault | None -> false) in
              check "the original bridge setup fault propagates after shutdown" (run ());
              check "an aborted parent handoff never enters the reader body"
                (Atomic.get entered = (match phase with Some (Research_endpoint.For_test.Before_bridge_spawn | After_bridge_spawn) -> 0 | _ -> 1));
              settled ()) faults) phases;
          Gc.full_major (); Gc.full_major ();
          for index = 0 to Weak.length sources - 1 do
            check "joined bridge readers retain no callback source graph" (not (Weak.check sources index))
          done);
      check "bridge failure matrix restores the descriptor baseline" (descriptors () = before));

  run "ordered fallback releases the routing mutex while new input awaits its owner" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-fallback-owner-" and build = "owner" in
      let before = descriptors () and weak = Weak.create 1 in
      let exercise () =
        let source = Graded.Source.make ~uri:"memory:///fallback-owner" ~version:0 (String.make 65536 'o') in
        Weak.set weak 0 (Some source);
        let constructing = Atomic.make false and waiting = Atomic.make false and release = Atomic.make false in
        let finished = Atomic.make 0 and closed = Atomic.make 0 and local_calls = Atomic.make 0 in
        let remote_calls = Atomic.make 0 in
        let tool call = {Mcp_server.name = "read"; description = "ordered fallback";
            input_schema = J.Object []; output_schema = J.Object []; read_only = true;
            destructive = false; idempotent = true; prompt = (fun _ -> false); call} in
        let checkpoint = function Research_endpoint.For_test.Route_waiting -> Atomic.set waiting true | _ -> () in
        let standalone () =
          ignore (Sys.opaque_identity source);
          Atomic.set constructing true;
          await release "the local factory never released its logical owner";
          {Research_bridge.session = {Mcp_server.tools = [tool (fun _ -> Atomic.incr local_calls;
                             J.Object ["owner", J.String "local"; "handle", J.String "owner:held"])];
                        load = (fun () -> J.Object []); finish = (fun () -> Atomic.incr finished)};
           issued = (fun value -> ignore (Sys.opaque_identity source); value = "owner:held");
           marker = "owner:"; empty = (fun () -> false); close = (fun () -> Atomic.incr closed)} in
        let authority = silent_authority ~root ~build and remote = ref None in
        let client = relay ~root ~build ~checkpoint standalone in
        Fun.protect ~finally:(fun () -> Atomic.set release true; stop_silent authority;
            ignore (stop_relay client); Option.iter S.close !remote) (fun () ->
            initialize_relay client;
            unanswered_requests client;
            await_silent authority "the authority did not accept the two requests";
            stop_silent authority;
            await constructing "fallback never constructed its local authority";
            send client.fd "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"tools/call\",\"params\":{\"name\":\"read\",\"arguments\":{}}}\n";
            await waiting "new input could not acquire the physical mutex while fallback called its factory";
            check "new input cannot overtake pending replay" (Atomic.get local_calls = 0);
            Atomic.set release true;
            let answers = List.init 3 (fun _ -> relay_line client) in
            check "non-tool replay finishes before later client requests"
              (List.map (J.member "id") answers = List.map J.integer [2; 3; 4]
               && List.for_all (fun value -> J.member_opt "result" value <> None) answers);
            client.serial <- 4;
            check "a tool list from the departed authority is not announced as changed"
              (not (List.mem "notifications/tools/list_changed" client.notices));
            remote := Some (S.listen ~root ~build ~unsaved:Fun.id (fun _peer ->
                {Mcp_server.tools = [tool (fun _ -> Atomic.incr remote_calls; J.Object [])];
                 load = (fun () -> J.Object []); finish = ignore}));
            ignore (relay_request client "ping" (J.Object []));
            let answer = relay_request client "tools/call" (J.Object ["name", J.String "read";
                "arguments", J.Object ["handle", J.String "owner:held"]]) in
            check "opaque local handles remain with their original owner after reattachment"
              (J.member "owner" (J.member "structuredContent" (J.member "result" answer)) = J.String "local"
               && Atomic.get local_calls = 2 && Atomic.get remote_calls = 0);
            check "the loss of the shared authority is reported to the client as a log message"
              (List.mem "notifications/message" client.notices);
            check "moving from the standalone service that listed the tools announces that they may have changed"
              (List.mem "notifications/tools/list_changed" client.notices));
        check "ordered fallback closes its authority exactly once"
          (Atomic.get finished = 1 && Atomic.get closed = 1) in
      exercise ();
      Gc.full_major (); Gc.full_major ();
      check "the bounded routing owner retains no retired source graph" (not (Weak.check weak 0));
      check "ordered fallback restores every descriptor" (descriptors () = before));

  run "faulted fallback drains release waiting input and every unpublished authority" (fun () ->
      let faults = [Out_of_memory; Stack_overflow; Graded.Search_control.Cancelled; Failure "fallback owner"; Sys.Break] in
      let cases = List.map (fun fault -> Research_endpoint.For_test.Local_before_publish, fault) faults
        @ [Research_endpoint.For_test.Route_waiting, Out_of_memory] in
      let weak = Weak.create (List.length cases) in
      List.iteri (fun index (stage, fault) ->
          let root = temporary_directory "graded-fallback-fault-" and build = "fault" in
          let before = descriptors () and connections = Mcp_server.For_test.connections () in
          let exercise () =
            let source = Graded.Source.make ~uri:"memory:///fallback-fault" ~version:index (String.make 65536 'f') in
            Weak.set weak index (Some source);
            let constructing = Atomic.make false and waiting = Atomic.make false and release = Atomic.make false in
            let created = Atomic.make 0 and finished = Atomic.make 0 and closed = Atomic.make 0 in
            let checkpoint = function
              | Research_endpoint.For_test.Route_waiting ->
                  Atomic.set waiting true;
                  if stage = Research_endpoint.For_test.Route_waiting then raise fault
              | Research_endpoint.For_test.Local_before_publish ->
                  Atomic.set constructing true;
                  await release "the faulted fallback callback was never released";
                  if stage = Research_endpoint.For_test.Local_before_publish then raise fault
              | _ -> () in
            let standalone () =
              Atomic.incr created;
              {Research_bridge.session = {Mcp_server.tools = []; load = (fun () -> ignore (Sys.opaque_identity source); J.Object []);
                            finish = (fun () -> Atomic.incr finished; failwith "secondary fallback finish")};
               issued = (fun _ -> false); marker = "fault:"; empty = (fun () -> false);
               close = (fun () -> Atomic.incr closed; raise Stack_overflow)} in
            let authority = silent_authority ~root ~build in
            let client = relay ~root ~build ~checkpoint standalone in
            (* A replay that fails of itself is answered with its failure and
               routing continues; a control fault ends the session. *)
            let confined = stage = Research_endpoint.For_test.Local_before_publish && Graded.Control_exception.confined fault in
            Fun.protect ~finally:(fun () -> Atomic.set release true; stop_silent authority; ignore (stop_relay client)) (fun () ->
                initialize_relay client;
                unanswered_requests client;
                await_silent authority "the fault fixture never accepted its requests";
                stop_silent authority;
                await constructing "the fault fixture never began fallback publication";
                send client.fd "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}\n";
                send client.fd "{\"jsonrpc\":\"2.0\",\"id\":4";
                await waiting "faulted fallback kept the physical mutex locked";
                Atomic.set release true;
                let answers = if confined then List.init 2 (fun _ -> relay_line client) else relay_until_eof client in
                check "each pending request receives one answer after routing faults"
                  (List.length answers = 2 && List.for_all (fun id ->
                       List.length (List.filter (fun value -> J.member_opt "id" value = Some (J.integer id)) answers) = 1) [2; 3]);
                let answer id = List.find (fun value -> J.member_opt "id" value = Some (J.integer id)) answers in
                let failed value = J.member_opt "error" value <> None
                                   && J.member "code" (J.member "error" value) = J.integer (-32603)
                                   && failure_code value <> None in
                if confined then (
                  check "a confined replay failure answers only its own request, with its stable code" (failed (answer 2));
                  check "routing continues past a confined replay failure" (J.member_opt "result" (answer 3) <> None))
                else if stage = Research_endpoint.For_test.Local_before_publish then
                  check "a control fault in a drain fails its requests" (List.for_all failed answers)
                else check "a failed waiter leaves the live drain intact"
                    (List.for_all (fun value -> J.member_opt "result" value <> None) answers);
                check "waiting input preserves the original fallback fault, and only a control fault ends routing"
                  (match stop_relay client with
                   | Some actual -> not confined && actual == fault
                   | None -> confined));
            check "failure closes every partial owner once and prevents a second factory"
              (Atomic.get created = 1 && Atomic.get finished = 1 && Atomic.get closed = 1) in
          exercise ();
          check "faulted drains restore descriptor and admission counts"
            (descriptors () = before && Mcp_server.For_test.connections () = connections)) cases;
      Gc.full_major (); Gc.full_major ();
      for index = 0 to Weak.length weak - 1 do
        check "faulted drain ownership retains no authority source graph" (not (Weak.check weak index))
      done);

  run "initialize phase is published before the client can acknowledge its reply" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-relay-initialize-" and build = "initialize" in
      let acknowledged = Atomic.make false and first = Atomic.make true and retired = Atomic.make false in
      let tool call = {Mcp_server.name = "read"; description = "initialize ordering";
          input_schema = J.Object []; output_schema = J.Object []; read_only = true;
          destructive = false; idempotent = true; prompt = (fun _ -> false); call} in
      let session call = {Mcp_server.tools = [tool call]; load = (fun () -> J.Object []); finish = ignore} in
      let server = S.listen ~root ~build ~unsaved:Fun.id (fun _peer -> session (fun _ ->
          Atomic.set acknowledged true; J.Object ["owner", J.String "remote"])) in
      let checkpoint = function
        | Research_endpoint.For_test.Bridge_after_reply when Atomic.compare_and_set first true false ->
            let deadline = patient_deadline () in
            while not (Atomic.get acknowledged) do
              if Deadline.expired deadline then failwith "initialize notification never reached the authority";
              Unix.sleepf 0.001
            done
        | Research_endpoint.For_test.Bridge_retired -> Atomic.set retired true
        | _ -> () in
      let standalone () = {Research_bridge.session = session (fun _ -> J.Object ["owner", J.String "local"]);
          issued = (fun _ -> false); marker = "initialize:"; empty = (fun () -> true); close = ignore} in
      let client = relay ~root ~build ~checkpoint standalone in
      Fun.protect ~finally:(fun () -> Atomic.set acknowledged true; ignore (stop_relay client); S.close server) (fun () ->
          initialize_relay client;
          let params = J.Object ["name", J.String "read"; "arguments", J.Object []] in
          check "the client initialized notification crosses before the reader continues"
            (J.member_opt "result" (relay_request client "tools/call" params) <> None && Atomic.get acknowledged);
          S.close server;
          let deadline = patient_deadline () in
          while not (Atomic.get retired) do
            if Deadline.expired deadline then failwith "the authority never retired";
            Unix.sleepf 0.001
          done;
          let reply = relay_request client "tools/call" params in
          check "standalone fallback inherits the acknowledged ready phase"
            (J.member "owner" (J.member "structuredContent" (J.member "result" reply)) = J.String "local")));

  run "a closed reply pipe terminates an idle-open relay" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-relay-output-" and build = "output" in
      let entered = Atomic.make false and release = Atomic.make false in
      let before = descriptors () and connections = Mcp_server.For_test.connections () in
      let tool = {Mcp_server.name = "hold"; description = "closed output fixture";
          input_schema = J.Object []; output_schema = J.Object []; read_only = true;
          destructive = false; idempotent = true; prompt = (fun _ -> false);
          call = (fun _ -> Atomic.set entered true;
              let cancelled = Mcp_server.request_cancellation () in
              while not (Atomic.get release) && not (cancelled ()) do Unix.sleepf 0.001 done;
              J.Object [])} in
      let session _peer = {Mcp_server.tools = [tool]; load = (fun () -> J.Object []); finish = ignore} in
      let server = S.listen ~root ~build ~unsaved:Fun.id session in
      let client = relay ~piped:true ~root ~build (fun () -> failwith "closed output must not replay locally") in
      Fun.protect ~finally:(fun () -> Atomic.set release true; ignore (stop_relay client); S.close server) (fun () ->
          initialize_relay client;
          send client.fd "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"tools/call\",\"params\":{\"name\":\"hold\",\"arguments\":{}}}\n";
          let deadline = patient_deadline () in
          while not (Atomic.get entered) do
            if Deadline.expired deadline then failwith "the closed-output tool never started";
            Unix.sleepf 0.001
          done;
          send client.fd "{\"jsonrpc\":\"2.0\",\"id\":3";
          (* A reader that is merely slow never fails the relay; one that has
             closed its end does, at the next reply. *)
          Unix.close client.replies;
          client.replies_open <- false;
          Atomic.set release true;
          while not (Atomic.get client.ended) do
            if Deadline.expired deadline then failwith "a closed output left the relay waiting for stdin EOF";
            Unix.sleepf 0.001
          done;
          check "actual reply write failure is preserved after cleanup"
            (match stop_relay client with Some (Sys_error _ | Unix.Unix_error _) -> true | _ -> false));
      check "closed output restores descriptors and call admission"
        (descriptors () = before && Mcp_server.For_test.connections () = connections));

  run "a tool delivered before forwarding fails is never replayed locally" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-relay-forward-" and build = "forward" in
      let entered = Atomic.make false and armed = Atomic.make false and injected = Atomic.make false in
      let remote_calls = Atomic.make 0 and local_calls = Atomic.make 0 and local_created = Atomic.make 0 in
      let before = descriptors () in
      let tool call = {Mcp_server.name = "effect"; description = "uncertain forward fixture";
          input_schema = J.Object []; output_schema = J.Object []; read_only = false;
          destructive = true; idempotent = false; prompt = (fun _ -> false); call} in
      let session call = {Mcp_server.tools = [tool call]; load = (fun () -> J.Object []); finish = ignore} in
      let server = S.listen ~root ~build ~unsaved:Fun.id (fun _peer -> session (fun _ ->
          Atomic.incr remote_calls; Atomic.set entered true;
          let cancelled = Mcp_server.request_cancellation () in
          while not (cancelled ()) do Unix.sleepf 0.001 done;
          J.Object [])) in
      let checkpoint = function
        | Research_endpoint.For_test.Bridge_forwarded when Atomic.get armed && Atomic.compare_and_set injected false true ->
            let deadline = patient_deadline () in
            while not (Atomic.get entered) do
              if Deadline.expired deadline then failwith "the forwarded tool was not executed";
              Unix.sleepf 0.001
            done;
            raise (Unix.Unix_error (Unix.EPIPE, "write after delivery", ""))
        | _ -> () in
      let standalone () =
        Atomic.incr local_created;
        {Research_bridge.session = session (fun _ -> Atomic.incr local_calls; J.Object []);
         issued = (fun _ -> false); marker = "forward:"; empty = (fun () -> true); close = ignore} in
      let client = relay ~root ~build ~checkpoint standalone in
      Fun.protect ~finally:(fun () -> ignore (stop_relay client); S.close server) (fun () ->
          initialize_relay client;
          ignore (relay_request client "ping" (J.Object []));
          Atomic.set armed true;
          let answer = relay_request client "tools/call" (J.Object ["name", J.String "effect"; "arguments", J.Object []]) in
          check "a possibly executed write gets an unknown-outcome tool failure"
            (failure_code answer = Some "research.authority_lost"
             && J.member "isError" (J.member "result" answer) = J.Bool true);
          check "the non-idempotent tool executes only at its original authority"
            (Atomic.get injected && Atomic.get remote_calls = 1 && Atomic.get local_calls = 0 && Atomic.get local_created = 0);
          Unix.shutdown client.fd Unix.SHUTDOWN_SEND;
          check "uncertain forwarding emits no duplicate response" (relay_until_eof client = []));
      check "uncertain forwarding restores every descriptor" (descriptors () = before));

  run "fatal bridge readers settle accepted calls with stdin still open" (fun () ->
      let module S = Research_socket in
      let faults = [Out_of_memory; Stack_overflow; Graded.Search_control.Cancelled;
                    Failure "fatal reader"; Sys.Break] in
      let phases = [Research_endpoint.For_test.Bridge_before_response; Bridge_before_reply; Bridge_after_reply] in
      let sources = Weak.create 19 and index = ref 0 in
      let exercise ?(count = 2) phase fault fail_output =
        let root = temporary_directory "graded-reader-fatal-" and build = "fatal" in
        let before = descriptors () and connections = Mcp_server.For_test.connections () in
        let entered = Atomic.make 0 and release = Atomic.make false and armed = Atomic.make false in
        let once = Atomic.make false in
        let source_index = !index in incr index;
        let run () =
          let source = Graded.Source.make ~uri:"memory:///fatal-reader" ~version:source_index (String.make 65536 'r') in
          Weak.set sources source_index (Some source);
          let checkpoint current =
            ignore (Sys.opaque_identity source);
            if Atomic.get armed then (
              if current = phase && Atomic.compare_and_set once false true then raise fault;
              if current = Research_endpoint.For_test.Bridge_before_failure_write && fail_output then raise Stack_overflow) in
          let call _ =
            Atomic.incr entered;
            let cancelled = Mcp_server.request_cancellation () in
            while not (Atomic.get release) && not (cancelled ()) do Unix.sleepf 0.001 done;
            J.Object ["done", J.Bool true] in
          let tool = {Mcp_server.name = "hold"; description = "fatal reader fixture";
              input_schema = J.Object []; output_schema = J.Object []; read_only = true;
              destructive = false; idempotent = true; prompt = (fun _ -> false); call} in
          let session _peer = {Mcp_server.tools = [tool]; load = (fun () -> J.Object []); finish = ignore} in
          let server = S.listen ~root ~build ~unsaved:Fun.id session in
          let standalone () = failwith "a fatal reader must not replay tools locally" in
          let client = relay ~root ~build ~checkpoint standalone in
          Fun.protect ~finally:(fun () -> Atomic.set release true; ignore (stop_relay client); S.close server) (fun () ->
              initialize_relay client;
              List.iter (fun id -> send client.fd (J.encode (J.Object ["jsonrpc", J.String "2.0";
                  "id", J.integer id; "method", J.String "tools/call";
                  "params", J.Object ["name", J.String "hold"; "arguments", J.Object []]]) ^ "\n")) (if count = 1 then [2] else [2; 3]);
              let deadline = patient_deadline () in
              while Atomic.get entered <> count do
                if Deadline.expired deadline then failwith "the authority never accepted its pending tools";
                Unix.sleepf 0.001
              done;
              (* No newline and no client shutdown: the coordinator must abandon
                 this partial input when its reply reader terminates. *)
              send client.fd "{\"jsonrpc\":\"2.0\",\"id\":4";
              Atomic.set armed true;
              Atomic.set release true;
              let answers = relay_until_eof client in
              check "the fatal reader checkpoint actually ran" (Atomic.get once);
              if not fail_output then (
                check "each accepted call receives exactly one terminal answer" (List.length answers = count);
                List.iter (fun id -> check "no pending ID is lost or duplicated"
                    (List.length (List.filter (fun answer -> J.member_opt "id" answer = Some (J.integer id)) answers) = 1)) (if count = 1 then [2] else [2; 3]);
                let successes = List.filter (fun answer -> failure_code answer = None) answers in
                check "a reply sent before failure is preserved without a duplicate error"
                  (List.length successes = if phase = Research_endpoint.For_test.Bridge_after_reply then 1 else 0);
                List.iter (fun answer -> match failure_code answer with
                    | None -> ()
                    | Some code -> check "fatal failures are tool failures of a lost authority" (code = "research.authority_lost"))
                  answers)
              else check "failed terminal output still produces EOF" (answers = []);
              let result = stop_relay client in
              check "cleanup preserves the original control or foreign reader fault"
                (match result with Some actual -> actual == fault | None -> false)) in
        run ();
        check "fatal reader cleanup restores transport admission" (Mcp_server.For_test.connections () = connections);
        check "fatal reader cleanup restores every descriptor" (descriptors () = before) in
      List.iter (fun phase -> List.iter (fun fault -> exercise phase fault false) faults) phases;
      List.iter (fun fault -> exercise Research_endpoint.For_test.Bridge_before_reply fault true) [Out_of_memory; Sys.Break];
      List.iter (fun fault -> exercise ~count:1 Research_endpoint.For_test.Bridge_before_reply fault false)
        [Sys_error "reply output"; Unix.Unix_error (Unix.EPIPE, "reply output", "")];
      Gc.full_major (); Gc.full_major ();
      for i = 0 to !index - 1 do
        check "fatal reader ownership retains no request callback source graph" (not (Weak.check sources i))
      done);

  run "local transport construction failures retire every acquired owner" (fun () ->
      let root = temporary_directory "graded-local-ownership-" and build = "local" in
      let phases = [Research_endpoint.For_test.Local_service_created; Local_state_created; Local_connection_created; Local_before_publish] in
      let faults = [Out_of_memory; Stack_overflow; Graded.Search_control.Cancelled; Failure "local setup"; Sys.Break] in
      let cases = List.map (fun error -> error, Failure "finish cleanup", Failure "close cleanup", error) faults
        @ [Failure "primary setup", Sys.Break, Failure "close after interrupt", Sys.Break] in
      let sources = Weak.create 24 and before = descriptors () and transports = Mcp_server.For_test.connections () in
      List.iteri (fun p phase -> List.iteri (fun e (fault, finish_fault, close_fault, expected) ->
          let finished = Atomic.make 0 and closed = Atomic.make 0 in
          let run () =
            let index = 6 * p + e in
            let source = Graded.Source.make ~uri:"memory:///local-owner" ~version:index (String.make 65536 'l') in
            Weak.set sources index (Some source);
            let standalone () =
              {Research_bridge.session = {Mcp_server.tools = [];
                            load = (fun () -> ignore (Sys.opaque_identity source); J.Object []);
                            finish = (fun () -> Atomic.incr finished; raise finish_fault)};
               issued = (fun _ -> false); marker = "local-test:"; empty = (fun () -> true);
               close = (fun () -> Atomic.incr closed; raise close_fault)} in
            let checkpoint current =
              if current = phase then (
                check "the checkpoint sees exactly its acquired transport ownership"
                  (Mcp_server.For_test.connections () = transports + (if p >= 2 then 1 else 0));
                raise fault) in
            let router_fd, client_fd = Unix.socketpair ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
            let input = Unix.in_channel_of_descr router_fd in
            let output = Unix.out_channel_of_descr (Unix.dup ~cloexec:true router_fd) in
            let worker = Graded.Domain_budget.spawn (fun () ->
                match Research_endpoint.For_test.with_checkpoint checkpoint (fun () ->
                    Research_bridge.serve_agent ~attach_to_authority:false ~root ~build ~standalone:(fun ~fallback:_ -> standalone ()) input output) with
                | () -> close_in_noerr input; close_out_noerr output; None
                | exception error -> close_in_noerr input; close_out_noerr output; Some error) in
            Fun.protect ~finally:(fun () -> Unix.close client_fd) (fun () ->
                (* Unlike initialize, listing tools needs the standalone service. *)
                send client_fd "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/list\",\"params\":{}}\n";
                (try Unix.shutdown client_fd Unix.SHUTDOWN_SEND with
                 | Unix.Unix_error (Unix.ENOTCONN, _, _) -> ());
                drain client_fd;
                (* A failed setup that is not a control fault is confined to
                   the request it served. *)
                match Domain.join worker with
                | Some error -> error == expected
                | None -> Graded.Control_exception.confined expected) in
          check "local setup preserves the original control fault with shutdown interrupt priority" (run ());
          check "a failed setup finishes its session and closes authority exactly once"
            (Atomic.get finished = 1 && Atomic.get closed = 1);
          check "failed setup restores shared transport admission ownership"
            (Mcp_server.For_test.connections () = transports);
          check "failed local setup restores every descriptor" (descriptors () = before)) cases) phases;
      Gc.full_major (); Gc.full_major ();
      for index = 0 to Weak.length sources - 1 do
        check "failed local setup retains no source callback graph" (not (Weak.check sources index))
      done;
      let replies = ref [] in
      let state = Mcp_server.create ~version:build [] in
      let connection = Mcp_server.connect state (fun value -> replies := value :: !replies) in
      Mcp_server.handle connection "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2025-06-18\",\"capabilities\":{},\"clientInfo\":{\"name\":\"after-local-faults\",\"version\":\"1\"}}}";
      check "a later real protocol initialization succeeds after all failed constructors"
        (List.exists (fun value -> J.member_opt "result" value <> None) !replies);
      Mcp_server.disconnect connection;
      check "successful recovery leaves no transport quota debt" (Mcp_server.For_test.connections () = transports));

  run "an outside-lock empty probe rejects a bridge retired while it waits" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-retirement-probe-" and build = "retirement" in
      let retired = Atomic.make false and probing = Atomic.make false in
      let finished = Atomic.make 0 and closed = Atomic.make 0 and created = Atomic.make 0 in
      let remote = ref None and weak = Weak.create 1 and before = descriptors () in
      let exercise () =
        let source = Graded.Source.make ~uri:"memory:///retirement-probe" ~version:0 (String.make 65536 'r') in
        Weak.set weak 0 (Some source);
        let standalone () =
          Atomic.incr created;
          {Research_bridge.session = {Mcp_server.tools = []; load = (fun () -> ignore (Sys.opaque_identity source); J.Object []);
                        finish = (fun () -> Atomic.incr finished)};
           issued = (fun _ -> false); marker = "probe:";
           empty = (fun () ->
               ignore (Sys.opaque_identity source);
               if Atomic.compare_and_set probing false true then (
                 S.close (Option.get !remote);
                 let deadline = patient_deadline () in
                 while not (Atomic.get retired) do
                   if Deadline.expired deadline then failwith "empty callback held the routing lock";
                   Unix.sleepf 0.001
                 done);
               true);
           close = (fun () -> Atomic.incr closed)} in
        let checkpoint = function Research_endpoint.For_test.Bridge_retired -> Atomic.set retired true | _ -> () in
        let client = relay ~root ~build ~checkpoint standalone in
        match
          initialize_relay client;
          ignore (relay_request client "tools/list" (J.Object []));
          let session _peer = {Mcp_server.tools = []; load = (fun () -> J.Object []); finish = ignore} in
          remote := Some (S.listen ~root ~build ~unsaved:Fun.id session);
          let reply = relay_request client "ping" (J.Object []) in
          check "the fallback session answers after the concurrent bridge departure" (J.member_opt "result" reply <> None);
          check "the reader acquired the routing lock while the callback was blocked" (Atomic.get retired);
          check "a stale bridge probe does not close or replace the surviving local authority"
            (Atomic.get created = 1 && Atomic.get finished = 0 && Atomic.get closed = 0)
        with
        | () -> check "normal relay shutdown completes" (stop_relay client = None)
        | exception error -> ignore (stop_relay client); raise error in
      Fun.protect ~finally:(fun () -> Option.iter S.close !remote) exercise;
      check "the surviving authority ends exactly once at final shutdown" (Atomic.get finished = 1 && Atomic.get closed = 1);
      Gc.full_major (); Gc.full_major ();
      check "retired probes retain no callback source graph" (not (Weak.check weak 0));
      check "retirement probe restores the descriptor baseline" (descriptors () = before));

  run "an active local call is never probed or retired during attachment" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-retirement-active-" and build = "active" in
      let entered = Atomic.make false and release = Atomic.make false and owns_value = Atomic.make false in
      let probes = Atomic.make 0 and finished = Atomic.make 0 and closed = Atomic.make 0 in
      let remote = ref None and before = descriptors () in
      let tool name call = {Mcp_server.name; description = "retirement fixture";
          input_schema = J.Object []; output_schema = J.Object []; read_only = true;
          destructive = false; idempotent = true; prompt = (fun _ -> false); call} in
      let standalone () =
        let hold _ =
          Atomic.set entered true;
          while not (Atomic.get release) && not ((Mcp_server.request_cancellation ()) ()) do Unix.sleepf 0.001 done;
          Atomic.set owns_value true;
          J.Object ["handle", J.String "local:held"] in
        {Research_bridge.session = {Mcp_server.tools = [tool "hold" hold; tool "read" (fun _ -> J.Object ["owner", J.String "local"])];
                      load = (fun () -> J.Object []); finish = (fun () -> Atomic.incr finished; Atomic.set owns_value false)};
         issued = (fun value -> value = "local:held" && Atomic.get owns_value); marker = "local:";
         empty = (fun () -> Atomic.incr probes; not (Atomic.get owns_value)); close = (fun () -> Atomic.incr closed)} in
      let client = relay ~root ~build standalone in
      Fun.protect ~finally:(fun () -> Atomic.set release true; ignore (stop_relay client); Option.iter S.close !remote) (fun () ->
          initialize_relay client;
          client.serial <- 2;
          send client.fd "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"tools/call\",\"params\":{\"name\":\"hold\",\"arguments\":{}}}\n";
          let deadline = patient_deadline () in
          while not (Atomic.get entered) do
            if Deadline.expired deadline then failwith "the local tool never started";
            Unix.sleepf 0.001
          done;
          let session _peer = {Mcp_server.tools = []; load = (fun () -> J.Object []); finish = ignore} in
          remote := Some (S.listen ~root ~build ~unsaved:Fun.id session);
          check "the attached authority answers while the local operation is still running"
            (J.member_opt "result" (relay_request client "ping" (J.Object [])) <> None);
          check "an active local transport is rejected before calling its empty callback"
            (Atomic.get probes = 0 && Atomic.get finished = 0 && Atomic.get closed = 0);
          Atomic.set release true;
          let result = relay_line client in
          check "the original local operation still returns its owned value" (J.member_opt "id" result = Some (J.integer 2));
          let reply = relay_request client "tools/call" (J.Object ["name", J.String "read";
              "arguments", J.Object ["handle", J.String "local:held"]]) in
          check "its opaque handle is still routed to the original local owner"
            (J.member "owner" (J.member "structuredContent" (J.member "result" reply)) = J.String "local"));
      check "the active owner is cleaned up only at final shutdown" (Atomic.get finished = 1 && Atomic.get closed = 1);
      check "the active-call retirement fixture restores all descriptors" (descriptors () = before));

  run "a standalone service is closed once an authority serves the session and its last handle is released" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-retirement-release-" and build = "release" in
      let holds = Atomic.make false and finished = Atomic.make 0 and closed = Atomic.make 0 in
      let remote = ref None and before = descriptors () in
      let tool name call = {Mcp_server.name; description = "retirement fixture";
          input_schema = J.Object []; output_schema = J.Object []; read_only = false;
          destructive = false; idempotent = true; prompt = (fun _ -> false); call} in
      let standalone () =
        {Research_bridge.session = {Mcp_server.tools =
             [tool "open" (fun _ -> Atomic.set holds true; J.Object ["handle", J.String "local:held"]);
              tool "release" (fun _ -> Atomic.set holds false; J.Object ["owner", J.String "local"])];
           load = (fun () -> J.Object []); finish = (fun () -> Atomic.incr finished)};
         issued = (fun value -> value = "local:held" && Atomic.get holds); marker = "local:";
         empty = (fun () -> not (Atomic.get holds)); close = (fun () -> Atomic.incr closed)} in
      let client = relay ~root ~build standalone in
      Fun.protect ~finally:(fun () -> ignore (stop_relay client); Option.iter S.close !remote) (fun () ->
          initialize_relay client;
          ignore (relay_request client "tools/call" (J.Object ["name", J.String "open"; "arguments", J.Object []]));
          let session _peer = {Mcp_server.tools = []; load = (fun () -> J.Object []); finish = ignore} in
          remote := Some (S.listen ~root ~build ~unsaved:Fun.id session);
          ignore (relay_request client "ping" (J.Object []));
          check "a standalone service holding a handle survives the authority's return, and the client is told why"
            (Atomic.get closed = 0 && List.mem "notifications/message" client.notices);
          let released = relay_request client "tools/call" (J.Object ["name", J.String "release";
              "arguments", J.Object ["handle", J.String "local:held"]]) in
          check "its handle is still served where it was issued"
            (J.member "owner" (J.member "structuredContent" (J.member "result" released)) = J.String "local");
          (* The release's call ends just after its answer is sent. *)
          let deadline = patient_deadline () in
          while Atomic.get closed = 0 && not (Deadline.expired deadline) do
            ignore (relay_request client "ping" (J.Object []))
          done;
          check "once it holds no handle and runs no call, a later message closes it before the session ends"
            (Atomic.get finished = 1 && Atomic.get closed = 1));
      check "it is closed only once" (Atomic.get finished = 1 && Atomic.get closed = 1);
      check "the release retirement fixture restores all descriptors" (descriptors () = before));

  run "retirement finish and close callbacks run outside the routing lock and drain after faults" (fun () ->
      let module S = Research_socket in
      let faults = [Out_of_memory; Stack_overflow; Graded.Search_control.Cancelled; Failure "retirement cleanup"; Sys.Break] in
      let sources = Weak.create 10 in
      List.iter (fun phase -> List.iteri (fun index fault ->
          let root = temporary_directory "graded-retirement-cleanup-" and build = "cleanup" in
          let before = descriptors () and finished = Atomic.make 0 and closed = Atomic.make 0 in
          let remote = ref None and retired = Atomic.make false in
          let exercise () =
            let source = Graded.Source.make ~uri:"memory:///retirement-cleanup" ~version:(5 * phase + index) (String.make 65536 'c') in
            Weak.set sources (5 * phase + index) (Some source);
            let callback stage count () =
              ignore (Sys.opaque_identity source);
              Atomic.incr count;
              if stage = phase then (
                S.close (Option.get !remote);
                let deadline = patient_deadline () in
                while not (Atomic.get retired) do
                  if Deadline.expired deadline then failwith "retirement cleanup held the routing lock";
                  Unix.sleepf 0.001
                done;
                raise fault) in
            let standalone () =
              {Research_bridge.session = {Mcp_server.tools = []; load = (fun () -> J.Object []); finish = callback 0 finished};
               issued = (fun _ -> false); marker = "cleanup:"; empty = (fun () -> true); close = callback 1 closed} in
            let checkpoint = function Research_endpoint.For_test.Bridge_retired -> Atomic.set retired true | _ -> () in
            let client = relay ~root ~build ~checkpoint standalone in
            match
              initialize_relay client;
              ignore (relay_request client "tools/list" (J.Object []));
              let session _peer = {Mcp_server.tools = []; load = (fun () -> J.Object []); finish = ignore} in
              remote := Some (S.listen ~root ~build ~unsaved:Fun.id session);
              send client.fd "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"ping\",\"params\":{}}\n";
              drain client.fd;
              let result = stop_relay client in
              check "retirement propagates the exact cleanup fault after draining" (match result with Some error -> error == fault | None -> false);
              check "both cleanup callbacks run once despite the first error" (Atomic.get finished = 1 && Atomic.get closed = 1);
              check "the bridge reader can progress while retirement callback waits" (Atomic.get retired)
            with
            | () -> ()
            | exception error -> ignore (stop_relay client); raise error in
          Fun.protect ~finally:(fun () -> Option.iter S.close !remote) exercise;
          check "faulted retirement restores every descriptor" (descriptors () = before)) faults) [0; 1];
      Gc.full_major (); Gc.full_major ();
      for index = 0 to Weak.length sources - 1 do
        check "faulted retirement retains no source callbacks" (not (Weak.check sources index))
      done);

  run "listener constructor failures release gated domains, descriptors and captured callbacks" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-listener-constructor-" and build = "constructor" in
      let sources = Weak.create 20 and started = Atomic.make 0 in
      let phases = [Research_endpoint.For_test.Listener_lock_owned; Listener_bound; Before_listener_spawn; After_listener_spawn] in
      let faults = [Out_of_memory; Stack_overflow; Graded.Search_control.Cancelled; Failure "listener constructor"; Sys.Break] in
      let before = descriptors () in
      let fail index phase error =
        let source = Graded.Source.make ~uri:"memory:///listener-constructor" ~version:index (String.make 65536 'c') in
        Weak.set sources index (Some source);
        let checkpoint current =
          ignore (Sys.opaque_identity source);
          if current = phase then raise error in
        let session _peer =
          Atomic.incr started;
          {Mcp_server.tools = []; load = (fun () -> J.Object []); finish = ignore} in
        let caught = try
            Research_endpoint.For_test.with_checkpoint checkpoint (fun () -> S.listen ~root ~build ~unsaved:Fun.id session)
            |> S.close;
            false
          with actual -> actual == error in
        check "every constructor checkpoint preserves its exact error" caught;
        check "failed startup removes its own socket publication" (not (Sys.file_exists (Research_endpoint.path ~root)));
        check "failed startup restores the descriptor baseline" (descriptors () = before) in
      List.iteri (fun p phase -> List.iteri (fun e error -> fail (5 * p + e) phase error) faults) phases;
      check "an aborted startup never runs a productive session" (Atomic.get started = 0);
      (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
      for index = 0 to Weak.length sources - 1 do
        check "failed constructors retain no callback or domain source graph" (not (Weak.check sources index))
      done);

  run "listener recovery and faulted close drain every active client" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-listener-drain-" and build = "drain" in
      let faults = [Out_of_memory; Stack_overflow; Graded.Search_control.Cancelled; Failure "listener drain"; Sys.Break] in
      let phases = [Research_endpoint.For_test.Listener_joined; Client_joined; Socket_closed; Lock_closed; Listener_poll] in
      let before = descriptors () in
      List.iter (fun phase -> List.iter (fun error ->
          let armed = Atomic.make false and injected = Atomic.make false in
          let created = Atomic.make 0 and finished = Atomic.make 0 and sources = Weak.create 4 in
          let checkpoint current =
            if current = phase && Atomic.get armed then (
              if current <> Research_endpoint.For_test.Listener_poll || Atomic.compare_and_set injected false true then
                raise error) in
          let session _peer =
            let index = Atomic.fetch_and_add created 1 in
            let source = Graded.Source.make ~uri:"memory:///listener-drain" ~version:index (String.make 65536 'd') in
            Weak.set sources index (Some source);
            {Mcp_server.tools = []; load = (fun () -> J.Object []);
             finish = (fun () -> ignore (Sys.opaque_identity source); Atomic.incr finished)} in
          let server = Research_endpoint.For_test.with_checkpoint checkpoint (fun () -> S.listen ~root ~build ~unsaved:Fun.id session) in
          let connect () = match S.attach ~root ~build with
            | Attached {descriptor = fd; _} -> Unix.in_channel_of_descr fd
            | _ -> failwith "the recovered listener did not accept its client" in
          let clients = List.init 3 (fun _ -> connect ()) in
          let deadline = patient_deadline () in
          while Atomic.get created < 3 && not (Deadline.expired deadline) do Unix.sleepf 0.001 done;
          check "close tests own three actual active sessions" (Atomic.get created = 3);
          Atomic.set armed true;
          let clients = if phase = Research_endpoint.For_test.Listener_poll && error != Sys.Break then (
              while not (Atomic.get injected) && not (Deadline.expired deadline) do Unix.sleepf 0.001 done;
              check "the permanent listener actually encounters the injected poll fault" (Atomic.get injected);
              let fresh = connect () in
              let deadline = patient_deadline () in
              while Atomic.get created < 4 && not (Deadline.expired deadline) do Unix.sleepf 0.001 done;
              check "the listener accepts work after a poll fault" (Atomic.get created = 4);
              fresh :: clients) else clients in
          if phase = Research_endpoint.For_test.Listener_poll && error == Sys.Break then (
            while not (Atomic.get injected) && not (Deadline.expired deadline) do Unix.sleepf 0.001 done;
            check "an intentional listener interrupt reaches its boundary" (Atomic.get injected));
          let caught = try S.close server; None with actual -> Some actual in
          if phase = Research_endpoint.For_test.Listener_poll && error != Sys.Break then
            check "recovered poll faults do not become shutdown failures" (caught = None)
          else check "close preserves the first error and intentional interrupts"
              (match caught with Some actual -> actual == error | None -> false);
          check "a faulted finalizer still retires every active session" (Atomic.get finished = Atomic.get created);
          S.close server;
          List.iter close_in_noerr clients;
          check "faulted close removes the socket and restores all descriptors"
            (not (Sys.file_exists (Research_endpoint.path ~root)) && descriptors () = before);
          (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
          for index = 0 to Atomic.get created - 1 do
            check "holding a closed server retains no client source graphs" (not (Weak.check sources index))
          done;
          ignore (Sys.opaque_identity server)) faults) phases);

  run "accepted-client setup failures close sessions and descriptors before reporting" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-socket-ownership-" in
      let build = "socket-ownership" in
      let fault = Atomic.make None and finish_fault = Atomic.make false in
      let created = Atomic.make 0 and finished = Atomic.make 0 and active = Atomic.make 0 in
      let sources = Weak.create 64 in
      let checkpoint phase = match Atomic.get fault with
        | Some (expected, error) when phase = expected -> raise error
        | _ -> () in
      let session _peer =
        let index = Atomic.fetch_and_add created 1 in
        let source = Graded.Source.make ~uri:"memory:///socket-session" ~version:index (String.make 65536 's') in
        Weak.set sources index (Some source);
        Atomic.incr active;
        {Mcp_server.tools = []; load = (fun () -> J.Object []);
         finish = (fun () ->
             ignore (Sys.opaque_identity source);
             Atomic.incr finished;
             Atomic.decr active;
             if Atomic.get finish_fault then failwith "session finish fault")} in
      let before = descriptors () in
      let server = Research_endpoint.For_test.with_checkpoint checkpoint (fun () ->
          S.listen ~root ~build ~unsaved:Fun.id session) in
      let connection () =
        let fd = Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
        Unix.connect fd (Unix.ADDR_UNIX (Research_endpoint.path ~root));
        fd in
      let retire () =
        let fd = connection () in
        send fd (J.encode (J.Object ["graded", J.String "attach"; "protocol", J.integer Research_wire.protocol; "build", J.String build]) ^ "\n");
        (try Unix.shutdown fd Unix.SHUTDOWN_SEND with Unix.Unix_error _ -> ());
        drain fd;
        Unix.close fd in
      Fun.protect ~finally:(fun () -> S.close server) (fun () ->
          List.iter (fun phase ->
              List.iter (fun error ->
                  Atomic.set fault (Some (phase, error));
                  retire ();
                  check "each setup fault releases every session it created"
                    (Atomic.get active = 0 && Atomic.get created = Atomic.get finished))
                [Out_of_memory; Stack_overflow; Graded.Search_control.Cancelled;
                 Failure "socket setup fault"; Sys.Break])
            [Research_endpoint.For_test.Input_opened; Output_opened; Session_created; Before_client_spawn; After_client_spawn];
          Atomic.set fault None;
          Atomic.set finish_fault true;
          retire ();
          check "a failing session finalizer still releases its client"
            (Atomic.get active = 0 && Atomic.get created = Atomic.get finished);
          Atomic.set finish_fault false;
          let first_held = Atomic.get created in
          let concurrent = min 14 Graded.Domain_budget.clients in
          let held = List.init concurrent (fun _ ->
              let fd = connection () in
              send fd (J.encode (J.Object ["graded", J.String "attach"; "protocol", J.integer Research_wire.protocol; "build", J.String build]) ^ "\n");
              Unix.clear_nonblock fd;
              let input = Unix.in_channel_of_descr fd in
              check "independent clients can attach together"
                (J.member "graded" (J.parse (input_line input)) = J.String "attached");
              input) in
          let deadline = patient_deadline () in
          while Atomic.get active < concurrent && not (Deadline.expired deadline) do Unix.sleepf 0.01 done;
          check "concurrent client sessions retain their own live sources" (Atomic.get active = concurrent);
          Atomic.set fault (Some (Research_endpoint.For_test.After_client_spawn, Out_of_memory));
          retire ();
          Atomic.set fault None;
          Gc.full_major ();
          for index = first_held to first_held + concurrent - 1 do
            check "a failed handoff preserves every unrelated active session source" (Weak.check sources index)
          done;
          List.iter (fun input ->
              let fd = Unix.descr_of_in_channel input in
              Unix.shutdown fd Unix.SHUTDOWN_SEND;
              drain fd;
              close_in_noerr input) held;
          check "all concurrent sessions retire without losing listener capacity" (Atomic.get active = 0);
          let fd = connection () in
          send fd (J.encode (J.Object ["graded", J.String "attach"; "protocol", J.integer Research_wire.protocol; "build", J.String build]) ^ "\n");
          send fd "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2025-06-18\",\"capabilities\":{},\"clientInfo\":{\"name\":\"socket-test\",\"version\":\"1\"}}}\n";
          Unix.shutdown fd Unix.SHUTDOWN_SEND;
          Unix.clear_nonblock fd;
          let input = Unix.in_channel_of_descr fd in
          let handshake = J.parse (input_line input) and answer = J.parse (input_line input) in
          check "the listener still admits a fresh client after setup faults"
            (J.member "graded" handshake = J.String "attached" && J.member "id" answer = J.integer 1
             && J.member_opt "result" answer <> None);
          drain (Unix.descr_of_in_channel input);
          close_in_noerr input;
          check "successful and failed connections each finish exactly once"
            (Atomic.get active = 0 && Atomic.get created = Atomic.get finished);
          (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
          for index = 0 to Atomic.get created - 1 do
            check "closed client sessions retain no source callback graph" (not (Weak.check sources index))
          done);
      check "accepted-client failures leave no descriptors after listener close" (descriptors () = before));

  run "attachment depends on the bridge protocol, never the build" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-bridge-protocol-" and before = descriptors () in
      let peers = Atomic.make [] in
      let session peer =
        let rec record () = let seen = Atomic.get peers in
          if not (Atomic.compare_and_set peers seen (peer :: seen)) then record () in
        record ();
        {Mcp_server.tools = []; load = (fun () -> J.Object []); finish = ignore} in
      let server = S.listen ~root ~build:"authority-build" ~unsaved:Fun.id session in
      (* A session is created once its connection is served, after the reply. *)
      let served count =
        let deadline = patient_deadline () in
        while List.length (Atomic.get peers) < count && not (Deadline.expired deadline) do Unix.sleepf 0.001 done;
        Atomic.get peers in
      Fun.protect ~finally:(fun () -> S.close server) (fun () ->
          check "a bridge of another build speaking the protocol attaches"
            (match S.attach ~root ~build:"bridge-build" with
             | S.Attached {descriptor = fd; _} -> Unix.close fd; true
             | S.Refused _ | S.Unavailable _ | S.Absent -> false);
          check "its session is told its build, and that it accepts no edits across builds"
            (served 1 = [{Research_wire.build = "bridge-build"; allow_build_mismatch = false}]);
          check "a bridge that accepts edits across builds says so in its handshake"
            (match S.attach_to ~allow_build_mismatch:true Research_endpoint.Editor ~root ~build:"lenient-build" with
             | S.Attached {descriptor = fd; _} ->
                 Unix.close fd;
                 List.hd (served 2) = {Research_wire.build = "lenient-build"; allow_build_mismatch = true}
             | S.Refused _ | S.Unavailable _ | S.Absent -> false);
          let refused_for_good fields =
            let answer = handshake ~root fields in
            J.member "graded" answer = J.String "refused" && J.member "retry" answer = J.Bool false
            && J.member "build" answer = J.String "authority-build" in
          check "a bridge of another protocol is refused for good"
            (refused_for_good ["graded", J.String "attach"; "protocol", J.integer (Research_wire.protocol + 1); "build", J.String "future"]);
          check "a bridge from before bridge protocols is refused for good"
            (refused_for_good ["graded", J.String "attach"; "build", J.String "legacy"]));
      check "protocol handshakes restore every descriptor" (descriptors () = before));

  run "a bridge tells its client of an authority of another build, and may refuse one" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-build-mismatch-" in
      let session _peer = {Mcp_server.tools = []; load = (fun () -> J.Object []); finish = ignore} in
      let server = S.listen ~root ~build:"authority-build" ~unsaved:Fun.id session in
      Fun.protect ~finally:(fun () -> S.close server) (fun () ->
          let reasons = ref [] in
          let standalone ~fallback =
            reasons := fallback () :: !reasons;
            {Research_bridge.session = session (); issued = (fun _ -> false); marker = "mismatch:"; empty = (fun () -> true); close = ignore} in
          let lenient = relay_with ~root ~build:"bridge-build" standalone in
          Fun.protect ~finally:(fun () -> ignore (stop_relay lenient)) (fun () ->
              initialize_relay lenient;
              ignore (relay_request lenient "tools/list" (J.Object []));
              check "the client is told, as a log message, that the authority is of another build"
                (List.mem "notifications/message" lenient.notices);
              check "the authority serves the session" (!reasons = []));
          let strict = relay_with ~require_build_match:true ~root ~build:"bridge-build" standalone in
          Fun.protect ~finally:(fun () -> ignore (stop_relay strict)) (fun () ->
              initialize_relay strict;
              ignore (relay_request strict "tools/list" (J.Object []));
              check "an authority of another build is refused when a match is required"
                (match !reasons with [reason] -> contains reason "--require-build-match" | _ -> false);
              check "and the client is not told of an attachment" (not (List.mem "notifications/message" strict.notices)))));

  run "only a capacity refusal or an unfinished handshake is transient" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-attachment-outcomes-" and before = descriptors () in
      let refusal ?protocol ~retry reason =
        J.Object ((match protocol with Some version -> ["protocol", J.integer version] | None -> [])
                  @ ["graded", J.String "refused"; "build", J.String "scripted"; "reason", J.String reason]
                  @ (match retry with Some retry -> ["retry", J.Bool retry] | None -> [])) in
      let cases = [
        "a refusal marked for retry", Some (refusal ~protocol:Research_wire.protocol ~retry:(Some true) "the language server already serves 16 agents"), `Transient;
        "a handshake closed unanswered", None, `Transient;
        "a refusal not marked for retry", Some (refusal ~protocol:Research_wire.protocol ~retry:(Some false) "another protocol"), `Lasting;
        "a refusal from before bridge protocols", Some (refusal ~retry:None "the language server is build x, but graded_mcp is build y"), `Lasting;
        "an acceptance in another protocol", Some (J.Object ["graded", J.String "attached"; "protocol", J.integer (Research_wire.protocol + 1);
                                                            "build", J.String "future"]), `Lasting] in
      List.iter (fun (name, answer, expected) ->
          let authority = scripted_authority ~root answer in
          let outcome = S.attach ~root ~build:"bridge" in
          Domain.join authority;
          check name (match outcome, expected with
              | S.Unavailable _, `Transient | S.Refused _, `Lasting -> true
              | S.Attached {descriptor = fd; _}, _ -> Unix.close fd; false
              | _ -> false)) cases;
      check "the reason of a refusal reaches the bridge"
        (let authority = scripted_authority ~root (Some (refusal ~protocol:Research_wire.protocol ~retry:(Some true) "momentarily full")) in
         let outcome = S.attach ~root ~build:"bridge" in
         Domain.join authority;
         outcome = S.Unavailable "momentarily full");
      check "no socket is absent" (S.attach ~root ~build:"bridge" = S.Absent);
      check "attachment outcomes restore every descriptor" (descriptors () = before));

  run "closing a listener releases its root before draining its clients" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-listener-release-" and build = "release" in
      let release = Atomic.make false and finishing = Atomic.make false and closed = Atomic.make false in
      let draining _peer = {Mcp_server.tools = []; load = (fun () -> J.Object []);
                         finish = (fun () -> Atomic.set finishing true; await release "the draining session was never released")} in
      let server = S.listen ~root ~build ~unsaved:Fun.id draining in
      let fd = match S.attach ~root ~build with S.Attached {descriptor = fd; _} -> fd | _ -> failwith "the listener refused its client" in
      let closer = Graded.Domain_budget.spawn (fun () -> S.close server; Atomic.set closed true) in
      Fun.protect ~finally:(fun () -> Atomic.set release true; Domain.join closer; Unix.close fd) (fun () ->
          await finishing "the client was never drained";
          check "the socket is gone while a client still drains" (not (Sys.file_exists (Research_endpoint.path ~root)));
          let session _peer = {Mcp_server.tools = []; load = (fun () -> J.Object []); finish = ignore} in
          let successor = S.listen ~root ~build ~unsaved:Fun.id session in
          Fun.protect ~finally:(fun () -> S.close successor) (fun () ->
              check "a successor listens at once while its predecessor drains" (not (Atomic.get closed));
              check "agents attach to the successor"
                (match S.attach ~root ~build with S.Attached {descriptor = fd; _} -> Unix.close fd; true | _ -> false))));

  run "a claim keeps trying for the root until its holder releases it" (fun () ->
      let module S = Research_socket in
      let root = temporary_directory "graded-listener-claim-" and build = "claim" in
      let session _peer = {Mcp_server.tools = []; load = (fun () -> J.Object []); finish = ignore} in
      let holder = S.listen ~root ~build ~unsaved:Fun.id session in
      let reports = ref [] in
      let claim = S.claim ~interval:0.05 ~report:(fun report -> reports := report :: !reports) ~root ~build ~unsaved:Fun.id session in
      Fun.protect ~finally:(fun () -> S.abandon claim; Option.iter S.close (S.claimed claim); S.close holder) (fun () ->
          check "an occupied root leaves the claim waiting"
            (Option.is_none (S.claimed claim) && Option.is_some (S.pursue claim) && List.length !reports = 1);
          Unix.sleepf 0.1;
          ignore (S.pursue claim);
          check "the claim does not displace a live holder" (Option.is_none (S.claimed claim) && List.length !reports = 1);
          S.close holder;
          let deadline = patient_deadline () in
          let rec retry () = match S.pursue claim with
            | None -> ()
            | Some seconds ->
                if Deadline.expired deadline then failwith "the claim never took the released root";
                Unix.sleepf (Float.min 0.01 (seconds +. 0.001));
                retry () in
          retry ();
          check "the claim binds the released root" (Option.is_some (S.claimed claim) && List.length !reports = 2);
          check "agents attach to the claimant"
            (match S.attach ~root ~build with S.Attached {descriptor = fd; _} -> Unix.close fd; true | _ -> false)));

  run "routing survives a request the standalone service cannot serve" (fun () ->
      let root = temporary_directory "graded-routing-confined-" and build = "confined" in
      let attempts = Atomic.make 0 and finished = Atomic.make 0 and closed = Atomic.make 0 and reasons = ref [] in
      let tool = {Mcp_server.name = "read"; description = "confined routing";
                  input_schema = J.Object []; output_schema = J.Object []; read_only = true;
                  destructive = false; idempotent = true; prompt = (fun _ -> false); call = (fun _ -> J.Object [])} in
      let standalone ~fallback =
        reasons := fallback () :: !reasons;
        if Atomic.fetch_and_add attempts 1 = 0 then failwith "the standalone engine could not start";
        {Research_bridge.session = {Mcp_server.tools = [tool]; load = (fun () -> J.Object []); finish = (fun () -> Atomic.incr finished)};
         issued = (fun _ -> false); marker = "confined:"; empty = (fun () -> true); close = (fun () -> Atomic.incr closed)} in
      let client = relay_with ~root ~build standalone in
      Fun.protect ~finally:(fun () -> ignore (stop_relay client)) (fun () ->
          initialize_relay client;
          check "a ping is answered" (J.member_opt "result" (relay_request client "ping" (J.Object [])) <> None);
          check "initialize and ping create no standalone service" (Atomic.get attempts = 0);
          let failed = relay_request client "tools/list" (J.Object []) in
          check "a request whose service cannot start is answered with the reason and its stable code"
            (J.member "code" (J.member "error" failed) = J.integer (-32603)
             && failure_code failed = Some "internal.exception"
             && (match J.member "message" (J.member "error" failed) with
                 | J.String message -> contains message "could not start"
                 | _ -> false));
          let listed = relay_request client "tools/list" (J.Object []) in
          check "the next request is routed to a standalone service that starts"
            (match J.member_opt "result" listed with
             | Some result -> List.length (J.as_array (J.member "tools" result)) = 1
             | None -> false);
          check "the service learns why it serves the session"
            (List.for_all (fun reason -> contains reason "serves this root") !reasons && List.length !reasons = 2);
          check "a confined failure does not end the session" (stop_relay client = None));
      check "the service that started is finished once" (Atomic.get finished = 1 && Atomic.get closed = 1)));
  finish ()
