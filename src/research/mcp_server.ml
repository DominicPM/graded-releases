[@@@warning "+4"]

(** MCP protocol dispatch over newline-delimited JSON-RPC; see the interface. *)
module J = Graded_wire.Json
open Call_pool

type handoff = Call_pool.handoff = Register_call | Enqueue_task | Take_task | Run_task

type tool = {
  name : string;
  description : string;
  input_schema : J.t;
  output_schema : J.t;
  read_only : bool;
  destructive : bool;
  idempotent : bool; prompt : J.t -> bool;
  call : J.t -> J.t;
}

type session = { tools : tool list; load : unit -> J.t; finish : unit -> unit }

type phase = New | Initializing | Ready
(* The protocol versions served, the oldest first, and the first of them
   whose tool results carry structured content and whose tools declare
   output schemas. 2025-03-26 is not served: it requires JSON-RPC batches,
   which this server does not accept, and which later versions removed. *)
let protocol_versions = ["2024-11-05"; "2025-06-18"; "2025-11-25"]
let structured_from = "2025-06-18"

(* The severities of RFC 5424, the least severe first, by which a client
   chooses the log messages it receives. *)
let log_levels = ["debug"; "info"; "notice"; "warning"; "error"; "critical"; "alert"; "emergency"]

type t = { tools : tool list; version : string; mutable phase : phase; mutable structured : bool;
           load : (unit -> J.t) option }

let create ?(phase = New) ?load ~version tools = { tools; version; phase; structured = true; load }
let phase state = state.phase
let obj fields = J.Object fields
let str value = J.String value
let max_bytes = Graded_wire.Limits.agent.max_bytes

(* The version served to a client that asks for [requested]: that one if it
   is served, else the latest. *)
let negotiate requested =
  if List.mem requested protocol_versions then requested
  else List.nth protocol_versions (List.length protocol_versions - 1)

let structured_for requested = match requested with
  | Some requested -> negotiate requested >= structured_from
  | None -> true

let severity level =
  let rec index position = function
    | [] -> None
    | name :: rest -> if name = level then Some position else index (position + 1) rest in
  index 0 log_levels

let logs ~level message = match severity level, severity message with
  | Some threshold, Some severity -> severity >= threshold
  | None, _ | _, None -> true
let error id code message = obj ["jsonrpc", str "2.0"; "id", id;
    "error", obj ["code", J.integer code; "message", str message]]
let response id result = obj ["jsonrpc", str "2.0"; "id", id; "result", result]

let result_limit = max_bytes / 3 - 1024

(* A result carries its value twice, as structured content and as its text,
   inside the response's three levels of nesting. Escaping the text can
   double its size, so each copy is held to one third of the message limit and
   to the depth left beneath that nesting. A value beyond them is first sent
   with its largest strings and arrays cut short and a note of what was cut;
   only if that cannot make it fit does it become the call's error, and the
   response always encodes. *)
let result ?(structured = true) ~failed value =
  let encode value = J.encode ~max_bytes:result_limit ~max_depth:120 value in
  let encodable value = match J.encoded_size ~max_bytes:result_limit ~max_depth:120 value with
    | (_ : int) -> true
    | exception J.Unencodable _ -> false in
  let text, failed, value = match encode value with
    | text -> text, failed, value
    | exception J.Unencodable reason ->
        match Research_truncate.fit ~encodable value with
        | Some shrunk -> encode shrunk, failed, shrunk
        | None ->
            let value = Tool_failure.to_json (Tool_failure.make Response_unencodable ("the result could not be sent: " ^ reason)) in
            J.encode value, true, value in
  obj (["isError", J.Bool failed; "content", J.Array [obj ["type", str "text"; "text", str text]]]
       @ if structured then ["structuredContent", value] else [])

(* Resource tool-result bodies are immutable and shared. Per-call envelopes
   are prepared before queue admission, so early setup failure needs no result
   encoding allocation to choose its compact response. *)
let failure ~structured ~tool_call id code failure =
  if tool_call then response id (result ~structured ~failed:true (Tool_failure.to_json failure))
  else obj ["jsonrpc", str "2.0"; "id", id;
            "error", obj ["code", J.integer code; "message", str failure.error; "data", Tool_failure.to_json failure]]

let resource_result ~structured exn = match Tool_failure.of_exception exn with
  | Some failure -> result ~structured ~failed:true (Tool_failure.to_json failure)
  | None -> assert false
let memory_result = resource_result ~structured:true Out_of_memory
let stack_result = resource_result ~structured:true Stack_overflow
let plain_memory_result = resource_result ~structured:false Out_of_memory
let plain_stack_result = resource_result ~structured:false Stack_overflow

(* Outside a tool call there is no tool result to carry a confined failure,
   so it is the request's JSON-RPC error. *)
let request_failure id exn = match Graded.Control_exception.exhaustion exn with
  | Some {message; _} -> error id (-32000) ("Request stopped: " ^ message)
  | None -> error id (-32603) ("Internal error: " ^ Graded.Internal_error.describe exn)

let describe ~structured tool = obj (["name", str tool.name; "description", str tool.description;
    "inputSchema", tool.input_schema]
    @ (if structured then ["outputSchema", tool.output_schema] else []) @ [
    "annotations", obj ["readOnlyHint", J.Bool tool.read_only; "destructiveHint", J.Bool tool.destructive;
      "idempotentHint", J.Bool tool.idempotent; "openWorldHint", J.Bool false]])

let instructions =
  "Graded research explores proofs on private, immutable branches and changes source only by explicit, checked edits. Open a context with graded_context (a theory, imports, or a live source position), state a declaration without its proof with graded_formulate, and advance its branch with graded_experiment, which returns a new branch and leaves the input for other attempts. graded_inspect shows a branch's goals, the methods available, visible facts, or the handles this connection holds; graded_compose uses a proved helper, graded_compare weighs two strategies, and graded_materialize renders a proved branch as source. A branch is proved only when its status says so, after kernel reconstruction; an empty goal list alone is not a proof. To change a .grd file, prepare exact text or replacements with graded_commit, which checks the file and its importers and returns a token, then apply the token with graded_apply under an idempotency key; nothing else writes files. A token gone stale since another apply is rechecked by graded_apply itself, holding the commit lock if it goes stale again meanwhile, so that a green token lands while others keep landing; graded_commit refresh rechecks one without applying it. Submit long work with graded_manage submit and poll it with waitSeconds. Handles belong to this connection and are released when it closes; release unused ones with graded_manage release, and save a checkpoint to resume after reconnecting. Every failure has a stable code, and one marked retryable may be retried. Every result and failure carries load: the server's pressure (low, moderate, high or saturated), its numbers and, above low, advice drawn from them. Pace yourself by it: as pressure rises, send fewer calls at once, batch related edits into one graded_commit, reuse open contexts and branches, and put off preparing theories low in the import graph, whose importers must all be rechecked. A call that would spend its whole limit queued is refused at once as capacity.saturated with retryAfterSeconds: wait that long, or submit it as a job, which waits its turn; never retry at once in a loop."

(* A JSON-RPC message this server cannot accept as a request, answered as
   an invalid request (-32600); any other exception is the server's fault. *)
exception Invalid_request of string
let invalid_request message = raise (Invalid_request message)

(* Request parameters this server cannot accept, answered as invalid
   parameters (-32602). *)
exception Invalid_params of string
let invalid_params message = raise (Invalid_params message)

(* A text member of a request's parameters, which must be present. *)
let required_text params name =
  match[@warning "-4"] (try J.member_opt name params with J.Schema _ -> None) with
  | Some (J.String value) -> value
  | Some _ -> invalid_params (Printf.sprintf "params.%s must be a string" name)
  | None -> invalid_params (Printf.sprintf "params.%s is required" name)

let receive state message =
  let id = ref None in
  try
    let members = J.as_object message in
    id := List.assoc_opt "id" members;
    (* JSON-RPC allows only a string or a number as an identifier. *)
    (match[@warning "-4"] !id with None | Some (J.String _ | J.Number _) -> ()
     | Some _ -> invalid_request "JSON-RPC request ID must be a string or number");
    if J.field "jsonrpc" J.as_string message <> "2.0" then invalid_request "Expected JSON-RPC 2.0";
    let method_ = J.field "method" J.as_string message in
    let params = Option.value ~default:(obj []) (List.assoc_opt "params" members) in
    match !id with
    | None ->
        if method_ = "notifications/initialized" && state.phase = Initializing then state.phase <- Ready;
        None
    | Some id ->
        let answer value = Some (response id value) in
        if method_ = "ping" then answer (obj [])
        else if method_ = "initialize" then (
          if state.phase <> New then invalid_request "Connection already initialized";
          let version = negotiate (required_text params "protocolVersion") in
          state.phase <- Initializing;
          state.structured <- version >= structured_from;
          (* A bridged session can move to an authority of another build,
             whose tools may differ; the bridge then says so. *)
          answer (obj ["protocolVersion", str version;
            "capabilities", obj ["tools", obj ["listChanged", J.Bool true]; "logging", obj []];
            "serverInfo", obj ["name", str "graded"; "version", str state.version];
            "instructions", str instructions]))
        else if state.phase <> Ready then Some (error id (-32002) "Initialize this connection first")
        else if method_ = "logging/setLevel" then (
          (* The server itself logs nothing: the bridge, which sends the
             session's warnings, follows the level it sees requested. *)
          let level = required_text params "level" in
          if Option.is_none (severity level) then
            invalid_params ("params.level must be one of " ^ String.concat ", " log_levels);
          answer (obj []))
        else if method_ = "tools/list" then answer (obj ["tools", J.Array (List.map (describe ~structured:state.structured) state.tools)])
        else if method_ = "tools/call" then (
          let name = J.field "name" J.as_string params in
          match List.find_opt (fun tool -> tool.name = name) state.tools with
          | None -> Some (error id (-32602) ("Unknown tool: " ^ name))
          | Some tool ->
              let arguments = Option.value ~default:(obj []) (J.member_opt "arguments" params) in
              let value = try
                  if not (match[@warning "-4"] arguments with J.Object _ -> true | _ -> false) then
                    Tool_failure.invalid_argument "arguments must be a JSON object";
                  result ~structured:state.structured ~failed:false (tool.call arguments)
                with exn -> match Tool_failure.of_exception exn with
                  | Some failure -> result ~structured:state.structured ~failed:true (Tool_failure.to_json failure)
                  | None -> raise exn in
              answer value)
        else Some (error id (-32601) ("Unknown method: " ^ method_))
  with
  | J.Schema { path; message } -> Some (error (Option.value ~default:J.Null !id) (-32600) (J.schema_message path message))
  | Invalid_request message -> Some (error (Option.value ~default:J.Null !id) (-32600) message)
  | Invalid_params message -> Some (error (Option.value ~default:J.Null !id) (-32602) message)
  | exn when Graded.Control_exception.confined exn -> Some (request_failure (Option.value ~default:J.Null !id) exn)

(* The cancellation of the tools/call request running on this domain. *)
let request_cancelled = Domain.DLS.new_key (fun () -> fun () -> false)
let request_cancellation () = Domain.DLS.get request_cancelled

(* How long the tools/call request running on this domain waited for a call
   worker before one took it, in seconds. *)
let request_wait = Domain.DLS.new_key (fun () -> 0.)
let request_waited () = Domain.DLS.get request_wait

(* How the tools/call request running on this domain reports its progress:
   as [notifications/progress] under the request's [progressToken], or not
   at all when it gave none. *)
let request_progress = Domain.DLS.new_key (fun () -> fun (_ : string) -> ())
let report_progress message = Domain.DLS.get request_progress message

(* A tool call, queued for or running on a call worker. [cancelled] is set
   by the client's cancellation notification, or by the connection closing;
   either way the client no longer awaits the response. [task] is the call's
   place in the pool, which a call cancelled while still queued leaves.
   [escaped] holds [Sys.Break] should the call raise it, for the code
   serving the connection. *)
type call = {
  cancelled : bool Atomic.t;
  finished : bool Atomic.t;
  answered : bool Atomic.t;
  escaped : exn option Atomic.t;
  mutable task : task option;
  promptly : bool;  (* Served by the prompt workers, not the call workers. *)
}

(* The connections of the process open now. A lone one may use every call
   worker; while others are open, each has its share. *)
let open_connections = Atomic.make 0

module For_test = struct
  let connections () = Atomic.get open_connections
  let with_request_waited seconds action =
    let previous = Domain.DLS.get request_wait in
    Fun.protect ~finally:(fun () -> Domain.DLS.set request_wait previous) (fun () ->
        Domain.DLS.set request_wait seconds;
        action ())
end

let max_calls () =
  if Atomic.get open_connections > 1 then Graded.Domain_budget.calls_per_connection else Graded.Domain_budget.call_workers

(* A call beyond what the server takes is a failed tool result that the
   client may retry, not a protocol error, with the server's load. *)
let capacity state id message =
  let failure = Tool_failure.make ~retryable:true Capacity message in
  let load = Option.map (fun load -> load ()) state.load in
  response id (result ~structured:state.structured ~failed:true (Tool_failure.to_json {failure with load}))

(* A message that cannot be encoded is not sent: a response becomes its
   request's error instead. *)
let encoded message =
  match J.encode ~max_bytes message with
  | text -> text
  | exception J.Unencodable reason ->
      let[@warning "-4"] id = match message with J.Object fields -> List.assoc_opt "id" fields | _ -> None in
      J.encode (error (Option.value ~default:J.Null id) (-32603) ("The response could not be sent: " ^ reason))

type connection = {
  state : t;
  send : J.t -> unit;
  mutable calls : (string, call) Hashtbl.t;
  before_handoff : handoff -> unit;
  calls_lock : Mutex.t;
  call_finished : Condition.t;
  closed : bool Atomic.t;
  write_failed : bool Atomic.t;  (* Whether a response that could not be written has been reported. *)
}

let connect ?(before_handoff = fun _ -> ()) state send =
  let connection = {state; send; before_handoff; calls = Hashtbl.create 16; calls_lock = Mutex.create (); call_finished = Condition.create ();
                    closed = Atomic.make false; write_failed = Atomic.make false} in
  Atomic.incr open_connections;
  connection

(* Why a response could not be written, which ends its connection: said once
   for the connection, whatever the number of calls still outstanding on it,
   each of which finds the same closed output. *)
let report_write_failure connection exn =
  if not (Atomic.exchange connection.write_failed true) then
    let reason = match exn with
      | Sys_error reason -> reason
      | Unix.Unix_error (error, _, _) -> Unix.error_message error
      | exn -> Printexc.to_string exn in
    Graded.Stderr_line.print
      ("graded_mcp: a response could not be written, so the client's connection is closed and its other \
        outstanding responses are dropped: " ^ reason)

let idle connection = Mutex.protect connection.calls_lock (fun () -> Hashtbl.length connection.calls = 0)

let with_calls connection action = Mutex.protect connection.calls_lock action
let key id = J.encode ~max_bytes id

(* A call that has ended wakes whoever awaits it. *)
let finish connection ~id_key call =
  (* The producer allocated this finalizer before publishing the task. Use
     no new cleanup closures or optional lookup wrappers while unwinding. *)
  Mutex.lock connection.calls_lock;
  try
    call.task <- None;
    Atomic.set call.finished true;
    if Option.is_none (Atomic.get call.escaped) then (
      try
        if Hashtbl.find connection.calls id_key == call then Hashtbl.remove connection.calls id_key
      with Not_found -> ());
    Condition.broadcast connection.call_finished;
    Mutex.unlock connection.calls_lock
  with exn -> Mutex.unlock connection.calls_lock; raise exn

(* A cancelled call that was still queued is withdrawn, and so finishes
   without running or answering; one already running observes its
   cancellation. Called holding the connection's lock. *)
let cancel connection call =
  Atomic.set call.cancelled true;
  match call.task with
  | Some task when (if call.promptly then Prompt.withdraw task else Workers.withdraw task) ->
      call.task <- None;
      Atomic.set call.finished true;
      Condition.broadcast connection.call_finished
  | _ -> ()

(* Finished calls are forgotten, and [Sys.Break] that one raised is
   re-raised to the code serving the connection. *)
let reap connection =
  let escaped = with_calls connection (fun () ->
      let escaped = ref None in
      Hashtbl.filter_map_inplace (fun _ call ->
          if Atomic.get call.finished then (
            (match Atomic.get call.escaped with Some exn when Option.is_none !escaped -> escaped := Some exn | _ -> ());
            None)
          else Some call) connection.calls;
      !escaped) in
  Option.iter raise escaped

(* A tool call runs on a call worker, so the connection keeps reading:
   cancellations are answered while it runs or waits. A call its tool says
   must answer promptly, such as a poll or the server's status, runs on a
   prompt worker instead, so that it never waits behind the calls it
   watches. *)
let dispatch ~bytes ({state; send; _} as connection) message =
  let field name = try List.assoc_opt name (J.as_object message) with J.Schema _ -> None in
  let[@warning "-4"] text name = match field name with Some (J.String value) -> Some value | _ -> None in
  (* Absent or ill-typed parameters are empty. *)
  let[@warning "-4"] params = match field "params" with Some (J.Object _ as params) -> params | _ -> obj [] in
  (* Only a cancellation notification is handled apart. *)
  match[@warning "-4"] field "id", text "method" with
  | None, Some "notifications/cancelled" ->
      Option.iter (fun id -> with_calls connection (fun () ->
          Option.iter (cancel connection) (Hashtbl.find_opt connection.calls (key id))))
        (J.member_opt "requestId" params)
  | Some (J.String _ | J.Number _ as id), Some "tools/call" when state.phase = Ready && text "jsonrpc" = Some "2.0" ->
      reap connection;
      (* Whether the call must answer promptly, as its tool says of its
         arguments; an unknown tool or ill-formed arguments say no, and the
         call reports them in its turn. *)
      let promptly = match[@warning "-4"] J.member_opt "name" params with
        | Some (J.String name) ->
            (match List.find_opt (fun (tool : tool) -> tool.name = name) state.tools with
             | Some tool ->
                 let arguments = Option.value ~default:(obj []) (J.member_opt "arguments" params) in
                 (try tool.prompt arguments with exn when not (Graded.Control_exception.is_control exn) -> false)
             | None -> false)
        | _ -> false in
      with_calls connection (fun () ->
          let calls = connection.calls and id_key = key id in
          let pooled = Hashtbl.fold (fun _ call count -> if call.promptly then count else count + 1) calls 0 in
          if Hashtbl.mem calls id_key then send (error id (-32600) "Request ID is already in use")
          else if not promptly && pooled >= max_calls () then
            send (capacity state id (Printf.sprintf
              "This connection already has %d tool calls running or queued, the most it may; retry when one finishes"
              (max_calls ())))
          else (
            (* The parsed graph and encoded ID are what task closures retain.
               Count payload storage independently of wire bytes; call/task
               bookkeeping remains bounded separately by the call count. *)
            let word = Sys.word_size / 8 in
            let id_bytes = word * (2 + String.length id_key / word) in
            let resident_bytes =
              if id_bytes > byte_limit then max_int else
              match J.retained_bytes ~max_bytes:(byte_limit - id_bytes) message with
              | bytes -> id_bytes + bytes
              | exception J.Unencodable _ -> max_int in
            let call = {cancelled = Atomic.make false; finished = Atomic.make false; answered = Atomic.make false; escaped = Atomic.make None;
                        task = None; promptly} in
            let received = Deadline.start () in
            let token = match J.member_opt "_meta" params with
              | Some (J.Object _ as meta) ->
                  (match J.member_opt "progressToken" meta with Some (J.String _ | J.Number _ as token) -> Some token | _ -> None)
              | _ -> None in
            let progress = match token with
              | None -> fun (_ : string) -> ()
              | Some token ->
                  let count = ref 0 in
                  fun message ->
                    if not (Atomic.get call.cancelled || Atomic.get call.finished) then (
                      incr count;
                      try send (obj ["jsonrpc", str "2.0"; "method", str "notifications/progress";
                                     "params", obj ["progressToken", token; "progress", J.integer !count;
                                                    "message", str message]])
                      with Sys_error _ -> ()) in
            let finish_call () = finish connection ~id_key call in
            let interrupted = Some Sys.Break in
            let interrupt_call () = Atomic.set call.escaped interrupted in
            let memory_packet = response id (if state.structured then memory_result else plain_memory_result)
            and stack_packet = response id (if state.structured then stack_result else plain_stack_result)
            and cancelled_packet = error id (-32800) "The request was cancelled" in
            let send_packet packet =
              if not (Atomic.get call.cancelled || Atomic.get call.answered) then (
                send packet; Atomic.set call.answered true) in
            let fail_call exn =
              match exn with
              | Sys.Break -> interrupt_call ()
              | _ when Atomic.get call.answered || Atomic.get call.cancelled -> ()
              | _ ->
                  let packet = match
                      (match exn with
                       | Out_of_memory -> memory_packet
                       | Stack_overflow -> stack_packet
                       | Graded.Control_exception.Cancelled -> cancelled_packet
                       | _ ->
                           match Tool_failure.of_exception exn with
                           | Some failure ->
                               response id (result ~structured:state.structured ~failed:true (Tool_failure.to_json failure))
                           | None -> Atomic.set call.escaped (Some exn); J.Null)
                    with
                    | packet -> packet
                    | exception Out_of_memory -> memory_packet
                    | exception Stack_overflow -> stack_packet
                    | exception Sys.Break -> interrupt_call (); J.Null in
                  if packet != J.Null then
                    (try send_packet packet with
                     | Sys.Break -> interrupt_call ()
                     | Out_of_memory | Stack_overflow -> ()) in
            let run_task release =
              let prepare () =
                (* Allocate cleanup closures before installing any request state.
                   The protections nest so a restoration fault cannot skip worker
                   release or completing the connection's call. *)
                let previous_cancelled = Domain.DLS.get request_cancelled
                and previous_progress = Domain.DLS.get request_progress
                and previous_wait = Domain.DLS.get request_wait in
                let restore () =
                  Domain.DLS.set request_cancelled previous_cancelled;
                  Domain.DLS.set request_progress previous_progress;
                  Domain.DLS.set request_wait previous_wait in
                let answer response =
                  release ();
                  match response with
                  | Some response when not (Atomic.get call.cancelled) ->
                      (try send response; Atomic.set call.answered true with exn when not (Graded.Control_exception.is_control exn) ->
                         report_write_failure connection exn)
                  | _ -> () in
                (* This boundary includes response construction and sending.
                   An exhausted encoder gets one compact failure attempt; a
                   transport that cannot send that either still finishes its
                   call. Only an interrupt is handed back to the connection. *)
                let recover exn = release (); fail_call exn in
                let run () =
                  try
                    Domain.DLS.set request_cancelled (fun () -> Atomic.get call.cancelled);
                    Domain.DLS.set request_progress progress;
                    Domain.DLS.set request_wait (Deadline.elapsed received);
                    (* A call cancelled as a worker took it never runs. *)
                    if not (Atomic.get call.cancelled) then answer (receive state message)
                  with exn -> recover exn in
                let with_local () = Graded.Control_exception.cleanup_first ~finally:restore run in
                Graded.Control_exception.cleanup_first ~finally:release with_local in
              (* The worker envelope owns early failure reporting and finish,
                 including allocation while initializing request-local keys. *)
              prepare () in
            let task release = connection.before_handoff Run_task; run_task release in
            (* Both the complete registration and optional task handle exist
               before the queue can make the task visible to another domain.
               The connection's call limit bounds this private copy. *)
            let registered = Hashtbl.copy calls in
            Hashtbl.add registered id_key call;
            let task = create_task ~before_handoff:connection.before_handoff ~fail:fail_call ~finish:finish_call ~interrupt:interrupt_call ~bytes ~resident_bytes task in
            let handle = Some task in
            connection.before_handoff Register_call;
            call.task <- handle;
            match (if promptly then Prompt.submit task else Workers.submit task) with
            | Accepted -> connection.calls <- registered
            | (Full | No_workers) as refusal ->
                call.task <- None;
                let message = match refusal with
                  | No_workers -> "The server cannot start a tool-call worker; retry when domain capacity is available"
                  | Full when promptly -> Printf.sprintf
                      "All %d workers serving polls, cancellations, releases and status are busy; retry shortly"
                      Graded.Domain_budget.prompt_workers
                  | Full -> Printf.sprintf
                      "The server's queue of tool calls is full (count, 64 MiB wire or 64 MiB decoded payload limit): at most %d calls wait for its %d workers; retry when one finishes"
                      Graded.Domain_budget.queued_calls Graded.Domain_budget.call_workers
                  | Accepted -> assert false in
                send (capacity state id message)))
  | _ -> Option.iter send (receive state message)

let handle connection line =
  if String.trim line <> "" then (
    let request_id = ref J.Null and request = ref true in
    try
      let message = Graded_wire.Limits.(parse agent) line in
      (* Only an object with an identifier is answered. *)
      (match[@warning "-4"] message with
       | J.Object fields -> (match List.assoc_opt "id" fields with
           | Some (J.String _ | J.Number _ as id) -> request_id := id
           | None -> request := false
           | _ -> ())
       | _ -> ());
      dispatch ~bytes:(String.length line) connection message
    with
    | J.Error { message; _ } -> connection.send (error J.Null (-32700) message)
    | exn when Graded.Control_exception.confined exn ->
        Graded.Stderr_line.print ("graded_mcp: " ^ Graded.Internal_error.describe exn);
        if !request then connection.send (request_failure !request_id exn))

let oversized connection = connection.send (error J.Null (-32700) "Message exceeds 16 MiB")

(* A closed connection awaits no response: every queued call is withdrawn,
   and every running call is cancelled and awaited, which its operation's own
   grace period normally bounds. A call that has not stopped within
   [disconnect_seconds] is left to end on its own, so that one operation that
   ignores its cancellation cannot hold the shutdown of the process. The
   connection no longer counts as open. *)
let disconnect_seconds = 45.

let disconnect ?(seconds = disconnect_seconds) connection =
  if not (Atomic.exchange connection.closed true) then Atomic.decr open_connections;
  with_calls connection (fun () -> Hashtbl.iter (fun _ call -> cancel connection call) connection.calls);
  let deadline = Deadline.after seconds in
  let running () = with_calls connection (fun () ->
      Hashtbl.fold (fun _ call running -> if Atomic.get call.finished then running else running + 1) connection.calls 0) in
  let rec await () =
    let count = running () in
    if count = 0 then ()
    else if Deadline.expired deadline then
      (try Graded.Stderr_line.print (Printf.sprintf
         "graded_mcp: %d tool call%s did not stop within %g s of the connection closing and %s left to end on %s own"
         count (if count = 1 then "" else "s") seconds (if count = 1 then "is" else "are") (if count = 1 then "its" else "their"))
       with _ -> ())
    else (Unix.sleepf 0.002; await ()) in
  await ();
  reap connection

let serve state input output =
  let module Output = Mcp_transport.Output in
  let destination = Unix.descr_of_out_channel output in
  let queue = Output.create destination in
  let descriptor = Unix.descr_of_in_channel input in
  Unix.set_nonblock descriptor;
  let readable = [descriptor] and writable = [destination] in
  (* The reading domain writes what the client has made room for. *)
  let wait () =
    let pending = Output.pending queue in
    match Unix.select readable (if pending then writable else []) [] 0.05 with
    | _, [], _ -> ()
    | _ -> Output.flush queue
    | exception Unix.Unix_error (Unix.EINTR, _, _) -> () in
  (* Build the connection action before registration. Its stack handler then
     covers allocation of the line decoder, callbacks and buffers. *)
  let run connection =
    Mcp_transport.read_lines_using ~stopping:(fun () -> false) ~wait input
      (function Mcp_transport.Line line -> handle connection line | Oversized -> oversized connection) in
  let connection = connect state (fun message -> Output.send queue (encoded message)) in
  match run connection with
  | () -> disconnect connection; Output.drain queue (Deadline.after Mcp_transport.drain_seconds); Output.close queue
  | exception exn ->
      disconnect connection;
      let backtrace = Printexc.get_raw_backtrace () in
      Output.close queue;
      Printexc.raise_with_backtrace exn backtrace
