[@@@warning "+4"]

(** The router that serves an agent from the live authority or from a
    standalone service; see the interface. *)
module J = Graded_wire.Json
open Research_socket
open Research_endpoint
open Research_wire

(* Serving one agent: a router between the live authority, while one of the
   same build accepts the attachment, and a standalone service, created once
   it is first needed and kept to the end. The router follows the session's
   lifecycle, and the requests a bridge to the authority has not answered,
   so that if the authority goes away the session carries on in the
   standalone service, and once an authority accepts it again, it carries on
   there. A request naming a handle of the standalone service is served by
   it, wherever the others go, until it holds no handle: then, while an
   authority serves the session, it is closed. *)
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
  marker : string option;  (** The text the authority's handles contain, if its handshake said. *)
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

(* Every string within a value that satisfies the predicate, once each, in
   the order first met. *)
let[@warning "-4"] strings_where predicate value =
  let rec gather found = function
    | J.String text -> if predicate text && not (List.mem text found) then text :: found else found
    | J.Array items -> List.fold_left gather found items
    | J.Object fields -> List.fold_left (fun found (_, value) -> gather found value) found fields
    | _ -> found in
  List.rev (gather [] value)

(* How many lost handles a refusal names, and how many authorities whose
   handles the router remembers as lost: enough for any session, while a
   router that outlives many restarts keeps a bounded list. *)
let lost_named = 20
let lost_remembered = 16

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

let serve_agent ?(attach_to_authority = true) ?(require_shared = false) ?(require_build_match = false)
    ?(allow_build_mismatch = false) ?(on_attached = ignore) ~root ~build ~standalone input output =
  (* Only lost protocol output ends the session; every other failure is
     confined to the request it concerns. *)
  let output_lost = Atomic.make false in
  let spill = Mcp_transport.spilling output in
  let write text = try Mcp_transport.spill_send spill text with error ->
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
  (* The handle markers of authorities that went away, the latest first, each
     with why: a request naming one of their handles is refused as lost,
     rather than relayed to an authority that never issued it. *)
  let lost = ref [] in
  (* What the router has learned of the session, guarded by [state_lock],
     which is taken within logical routing ownership when both are needed. *)
  let state_lock = Mutex.create () in
  let phase = ref Mcp_server.New and initialize = ref None and initialize_line = ref None
  and input_closed = ref false and arrivals = ref 0 in
  let key id = J.encode id in
  let advance to_ = Mutex.protect state_lock (fun () -> if rank to_ > rank !phase then phase := to_) in
  (* The client's initialize, under the ID whose answer no one sees. *)
  (* What the client should know of the session's authority, said on standard
     error at once and to the client as an MCP log message once it has
     initialized: an authority of another build, or the loss of the shared
     one. *)
  let notices = ref [] and log_level = ref "debug" in
  let flush_notices () =
    if Mutex.protect state_lock (fun () -> !phase) = Mcp_server.Ready then
      let pending, level = Mutex.protect state_lock (fun () -> let pending = !notices in notices := []; pending, !log_level) in
      if Mcp_server.logs ~level "warning" then List.iter (fun text ->
          try send (J.Object ["jsonrpc", J.String "2.0"; "method", J.String "notifications/message";
                              "params", J.Object ["level", J.String "warning"; "logger", J.String "graded"; "data", J.String text]])
          with Sys_error _ | Unix.Unix_error _ -> ()) (List.rev pending) in
  let notify text =
    Mutex.protect state_lock (fun () -> notices := text :: !notices);
    flush_notices () in
  (* Whether the client's results carry structured content, by the protocol
     version its initialize asked for. *)
  let structured () =
    let requested = match Option.bind (Mutex.protect state_lock (fun () -> !initialize_line)) parse_line with
      | Some message -> Option.bind (member "params" message) (text "protocolVersion")
      | None -> None in
    Mcp_server.structured_for requested in
  (* A request the router itself refuses is answered in a tool failure's
     shape, with its stable code, whatever the request. *)
  let refuse_request ~method_ id code failure =
    send (Mcp_server.failure ~structured:(structured ()) ~tool_call:(method_ = Some "tools/call") id code failure) in
  let method_of fields = match[@warning "-4"] List.assoc_opt "method" fields with
    | Some (J.String name) -> Some name
    | _ -> None in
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
      let fields = line_members ["id"; "method"] line in
      match List.assoc_opt "id" fields with
      | Some (J.String _ | J.Number _ as id) ->
          refuse_request ~method_:(method_of fields) id (-32001)
            (Tool_failure.make ~retryable:true Research_unavailable
               ("A shared research authority is required, but " ^ Atomic.get standalone_reason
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
        let failure = match Tool_failure.of_exception error with
          | Some failure -> failure
          | None -> Tool_failure.make Internal_exception (Graded.Internal_error.describe error) in
        (try report ("the standalone research service could not serve a request: " ^ failure.error) with Sys_error _ -> ());
        (* Only a request with an identifier gets an error. *)
        let fields = line_members ["id"; "method"] line in
        match[@warning "-4"] List.assoc_opt "id" fields with
        | Some (J.String _ | J.Number _ as id) ->
            refuse_request ~method_:(method_of fields) id (-32603)
              {failure with error = "The standalone research service could not serve this request: " ^ failure.error}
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
  (* The handles of authorities that went away that a line names, with why
     the latest of them went: their markers are looked for first, so that
     most lines are never built. A marker the attached authority uses again
     is not lost. *)
  let names_lost line =
    let current = match !bridge with Some b -> b.marker | None -> None in
    match List.filter (fun (marker, _) -> Some marker <> current && contains ~sub:marker line) !lost with
    | [] -> None
    | markers ->
        match Option.bind (parse_line line) (member "params") with
        | None -> None
        | Some params ->
            let handles = strings_where (fun text -> List.exists (fun (marker, _) -> contains ~sub:marker text) markers) params in
            if handles = [] then None else Some (handles, snd (List.hd markers)) in
  let refuse_lost ~method_ id (handles, reason) =
    let named = List.take lost_named handles and more = List.length handles - lost_named in
    refuse_request ~method_ id (-32602)
      (Tool_failure.make Handle_lost
         (Printf.sprintf "%s %s issued by a research authority that this session lost when %s, and %s gone with it, \
                          whatever serves the session now; reopen what is needed: restore a checkpoint, submit the job \
                          again or prepare the edit again"
            (String.concat ", " named ^ (if more > 0 then Printf.sprintf " and %d more" more else ""))
            (if List.length handles = 1 then "was" else "were") reason
            (if List.length handles = 1 then "is" else "are"))) in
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
        Option.iter (fun marker ->
            lost := List.take lost_remembered ((marker, reason) :: List.remove_assoc marker !lost)) b.marker;
        notify (Printf.sprintf "the shared research authority was lost: %s; the contexts, branches, jobs and edit tokens it \
                                issued are gone and must be reopened, and a call naming one is refused with handle.lost; \
                                %s" reason continuation);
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
                refuse_request ~method_:(Some request.method_) request.id (-32603)
                  (Tool_failure.make Research_authority_lost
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
           (try Mcp_transport.read_lines channel (function
                | Mcp_transport.Line line ->
                    (match write_response b checkpoint line with
                     | () -> ()
                     | exception (Sys_error _ | Unix.Unix_error _ as error) ->
                         (* Only authority input errors permit ordinary fallback.
                            A callback/output failure must terminate its owned
                            response; preserve the original error without an
                            allocating exception wrapper. *)
                         response_error := error;
                         raise_notrace Bridge_response_failed)
                | Mcp_transport.Oversized -> ())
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
  let open_bridge endpoint ~marker fd =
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
         let b = {fd; control_fd; control_open = true; endpoint; marker; ended; pending = Hashtbl.create 16;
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
        if with_route (fun () -> Option.is_some !local) then (
          let text = "a " ^ description endpoint ^ " accepted the session, so research continues there; the handles \
                      of the standalone service remain usable, and keep it and its memory until they are released: \
                      save a branch to keep with graded_manage checkpoint and restore it here, then release the \
                      standalone handles, whereupon that service is closed" in
          report text;
          notify text)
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
  let mismatch endpoint theirs =
    let text =
      if allow_build_mismatch then
        Printf.sprintf "attached to the %s, which is build %s while this graded_mcp is build %s; style, structure and \
                        proof rules at commit and apply come from the authority's build, as --allow-build-mismatch \
                        accepts, and each receipt says buildMismatch" (description endpoint) theirs build
      else
        Printf.sprintf "attached to the %s, which is build %s while this graded_mcp is build %s; research is served, \
                        but graded_commit and graded_apply are refused with commit.build_mismatch, since the \
                        authority's style, structure and proof rules would decide them (start graded_mcp with \
                        --allow-build-mismatch to accept them, or with --require-build-match to refuse such an \
                        authority)" (description endpoint) theirs build in
    report text;
    notify text in
  (* Why this endpoint does not serve the session, or [None] if none listens
     or it does. *)
  let attempt endpoint =
    let identity = match Unix.lstat (endpoint_path endpoint ~root) with
      | stat -> Some (Some (stat.st_dev, stat.st_ino))
      | exception Unix.Unix_error (Unix.ENOENT, _, _) -> None
      | exception (Graded.Refusal.Refused _ | Unix.Unix_error _) -> Some None in
    let deferred () = match List.assoc_opt endpoint !backoff with
      | Some (until, _) -> not (Deadline.expired until)
      | None -> false in
    match identity with
    | None -> forget endpoint; None
    | Some identity when Option.is_some identity && List.assoc_opt endpoint !declined = Some identity ->
        List.assoc_opt endpoint !reported
    | Some _ when deferred () -> List.assoc_opt endpoint !reported
    | Some identity ->
        let refuse endpoint reason =
          declined := (endpoint, identity) :: List.remove_assoc endpoint !declined;
          note endpoint reason in
        (* An editor of another build than this bridge's, beside a headless
           authority of its own, yields the session to that authority: the
           bridge's build is the newest the user has run, and the rules for
           style, structure and proof search come from the authority's. *)
        let endpoint, attachment = match attach_to ~allow_build_mismatch endpoint ~root ~build with
          | Attached {descriptor; build = theirs} as attached when endpoint = Editor && theirs <> build ->
              (match attach_to ~allow_build_mismatch Headless ~root ~build with
               | Attached {build = other; _} as alternative when other = build -> Unix.close descriptor; Headless, alternative
               | Attached {descriptor = spare; _} -> Unix.close spare; endpoint, attached
               | Refused _ | Unavailable _ | Absent -> endpoint, attached)
          | (Attached _ | Refused _ | Unavailable _ | Absent) as attachment -> endpoint, attachment in
        (match attachment with
         | Absent -> forget endpoint; None
         | Attached {descriptor; build = theirs} when require_build_match && theirs <> build ->
             Unix.close descriptor;
             refuse endpoint (Printf.sprintf "the %s is build %s, but this graded_mcp is build %s, and --require-build-match was given"
                                (description endpoint) theirs build)
         | Attached {descriptor; build = theirs; marker} ->
             forget endpoint;
             authority_seen := true;
             if theirs <> build then mismatch endpoint theirs;
             open_bridge endpoint ~marker descriptor;
             list_changed ();
             None
         | Refused reason -> refuse endpoint reason
         | Unavailable reason ->
             let delay = match List.assoc_opt endpoint !backoff with
               | Some (_, delay) -> Float.min retry_last (2. *. delay)
               | None -> retry_first in
             backoff := (endpoint, (Deadline.after delay, delay)) :: List.remove_assoc endpoint !backoff;
             authority_seen := true;
             note endpoint (reason ^ "; it is asked again shortly")) in
  let try_attach () =
    flush_notices ();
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
        flush_notices ();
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
        (* The bridge's own warnings follow the level the client chose; the
           request itself is answered by whoever serves the session. *)
        if method_ = Some "logging/setLevel" && id <> None then
          (match Option.bind (Option.bind (parse_line line) (member "params")) (text "level") with
           | Some level when List.mem level Mcp_server.log_levels -> Mutex.protect state_lock (fun () -> log_level := level)
           | Some _ | None -> ());
        match id, names_lost line with
        | Some id, Some lost -> refuse_lost ~method_ id lost
        | (Some _ | None), _ ->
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
                    let failure = Mcp_server.encoded
                        (Mcp_server.failure ~structured:(structured ()) ~tool_call:(method_ = "tools/call") id (-32603)
                           (Tool_failure.make Research_authority_lost
                              ("The research bridge to the " ^ description b.endpoint ^ " failed before " ^ explanation
                               ^ "; the bridge session ends"))) in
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
                  refuse_request ~method_ id (-32000)
                    (Tool_failure.make ~retryable:true Capacity
                       "the attachment's pending request budget is full or its ID is already pending; wait for its replies")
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
  (* The client's output is closed last, so that the answers the authority
     and the service still send reach it, within the time a client is given
     to read them. *)
  let close_output () =
    match Mcp_transport.spill_close spill ~seconds:Mcp_transport.drain_seconds with
    | () -> ()
    | exception error -> remember error in
  let finish () =
    (match
       Mutex.protect state_lock mark_closed_locked;
       finish_readers ();
       (match with_cleanup_route take_local_locked with
        | None -> ()
        | Some l -> close_local l)
     with
     | () -> ()
     | exception error -> close_output (); raise error);
    close_output ();
    if !cleanup_failed then raise !cleanup_error in
  let action () =
    Mcp_transport.read_lines ~stopped:(fun () -> Atomic.get terminal) input (function
      | Mcp_transport.Oversized ->
          with_route (fun () -> send (Mcp_server.error J.Null (-32700) "Message exceeds 16 MiB"))
      | Mcp_transport.Line line ->
          let fields = line_members ["id"; "method"] line in
          (* Only these two messages are notifications here. *)
          let[@warning "-4"] notification = match List.assoc_opt "id" fields, List.assoc_opt "method" fields with
            | Some (J.String _ | J.Number _), _ -> false
            | _, Some (J.String ("notifications/initialized" | "notifications/cancelled")) -> true
            | _ -> false in
          (* Every line first gives a standalone service that an authority
             has made redundant the chance to close, once its last handle is
             released and its calls have ended. *)
          retire_local ();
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
