(** The MCP tool-call boundary: a fault of a tool, or a resource it
    exhausts, memory among them, is a failed tool result under a stable
    code, never a JSON-RPC error, and the server keeps serving; cancellation
    is never answered as a fault, and an interrupt propagates. Calls run
    on a fixed pool of workers; one that finds none free waits in a bounded
    queue, which a cancelled call leaves without running. *)
open Graded
open Graded_research
open Graded_wire.Json
open Check

let encode json = Graded_wire.Json.encode json

let tool name call : Mcp_server.tool =
  {name; description = name; input_schema = Object ["type", String "object"]; output_schema = Object ["type", String "object"];
   read_only = true; destructive = false; idempotent = false; prompt = (fun _ -> false); call}

(* A gate that parked prompt calls, and the calls parked while a prompt call
   is served, wait at until it opens. *)
let held = Mutex.create () and released = Condition.create () and is_released = ref false
let hold () = Mutex.protect held (fun () -> while not !is_released do Condition.wait released held done)
let release_held () = Mutex.protect held (fun () -> is_released := true; Condition.broadcast released)

(* A gate that parked calls wait at until it opens. *)
let gate = Mutex.create () and opened = Condition.create () and is_open = ref false
let pass () = Mutex.protect gate (fun () -> while not !is_open do Condition.wait opened gate done)
let open_gate () = Mutex.protect gate (fun () -> is_open := true; Condition.broadcast opened)

(* Whether a call to the interrupt tool has begun, so that a test closing
   its connection knows the call runs rather than waits. *)
let interrupt_begun = ref false and interrupt_lock = Mutex.create () and interrupt_signal = Condition.create ()
let await_interrupt () =
  Mutex.protect interrupt_lock (fun () -> while not !interrupt_begun do Condition.wait interrupt_signal interrupt_lock done)

(* The arguments' [id] of every counted call that ran, and how long each
   waited for a worker. *)
let counted = ref [] and counted_lock = Mutex.create ()
let count arguments =
  let id = as_integer (member "id" arguments) in
  Mutex.protect counted_lock (fun () -> counted := (id, Mcp_server.request_waited ()) :: !counted);
  Object []

let tools = [
  tool "park" (fun _ -> pass (); Object []);
  tool "hold" (fun _ -> hold (); Object []);
  (* Answers at once, or, asked to hold, waits at the gate: a prompt call. *)
  {(tool "prompt" (fun arguments ->
       if member_opt "hold" arguments = Some (Bool true) then hold (); Object []))
   with prompt = (fun _ -> true)};
  tool "count" count;
  tool "violate" (fun _ -> Internal_error.violated "an injected fault");
  tool "unexpected" (fun _ -> raise Not_found);
  tool "misuse" (fun _ -> invalid_arg "an injected misuse");
  tool "refuse" (fun _ -> Refusal.refuse "an injected refusal");
  tool "fault" (fun _ -> Refusal.refuse_as Refusal.Fault "arith: an injected fault");
  tool "cancel" (fun _ -> raise Control_exception.Cancelled);
  tool "exhaust" (fun _ -> Control_exception.exceeded "an injected limit");
  tool "overflow" (fun _ -> raise Stack_overflow);
  tool "memory" (fun _ -> raise Out_of_memory);
  tool "interrupt" (fun _ ->
      Mutex.protect interrupt_lock (fun () -> interrupt_begun := true; Condition.broadcast interrupt_signal);
      raise Sys.Break);
]

(* The load a refusal for capacity carries. *)
let load () = Object ["pressure", String "saturated"]

let ready () = Mcp_server.create ~phase:Ready ~load ~version:"test" tools

let call ?(arguments = Object []) id name =
  Object ["jsonrpc", String "2.0"; "id", integer id; "method", String "tools/call";
          "params", Object ["name", String name; "arguments", arguments]]

let counting id = call ~arguments:(Object ["id", integer id]) id "count"

let cancellation id = Object ["jsonrpc", String "2.0"; "method", String "notifications/cancelled";
                              "params", Object ["requestId", integer id]]

(* The one response to a request, which must be a tool result. *)
let result = function
  | Some response when Option.is_none (member_opt "error" response) -> member "result" response
  | Some response -> failwith ("expected a tool result: " ^ encode response)
  | None -> failwith "expected a response"

let failure = Object ["code", String "internal.exception"; "outcome", String "defect"; "error", String "internal invariant violated: an injected fault"]

let budget = Object ["code", String "request.resource_limit"; "outcome", String "exhausted"; "error", String "an injected limit"]

let stack = Object ["code", String "resource.stack_exhausted"; "outcome", String "exhausted";
                    "error", String "the stack was exhausted: the input is nested too deeply"]

(* Running out of memory fails the one call, which may be retried. *)
let memory = Object ["code", String "resource.memory_exhausted"; "outcome", String "exhausted";
                     "error", String "the process could not allocate the memory this work needed, \
                                      as when other work holds most of it";
                     "retryable", Bool true]

(* Serve a connection, collecting what it sends from any domain. *)
let serve () =
  let sent = ref [] and lock = Mutex.create () in
  let connection = Mcp_server.connect (ready ()) (fun message -> Mutex.protect lock (fun () -> sent := message :: !sent)) in
  let response id =
    let deadline = patient_deadline () in
    let rec await () =
      match Mutex.protect lock (fun () -> List.find_opt (fun message -> member_opt "id" message = Some (integer id)) !sent) with
      | Some message -> message
      | None when Deadline.expired deadline -> failwith "no response arrived"
      | None -> Unix.sleepf 0.001; await () in
    await () in
  let answered id = Mutex.protect lock (fun () ->
      List.exists (fun message -> member_opt "id" message = Some (integer id)) !sent) in
  connection, response, answered

let () =
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
  reporting ["graded_mcp: a response could not be written"] (fun () ->
  run "queue handoff faults preserve calls, byte accounting and worker ownership" (fun () ->
      check "failed handoffs preserve queue and worker ownership" (succeeds_in_child ["graded_mcp: Out of memory"; "graded_mcp: Stack overflow"] (fun () ->
             let ensure message condition = if not condition then failwith message in
             let await message predicate =
               let deadline = patient_deadline () in
               while not (predicate ()) do
                 if Deadline.expired deadline then failwith message;
                 Unix.sleepf 0.001
               done in
             let fault = Atomic.make None in
             let before_handoff phase = match Atomic.get fault with
               | Some (wanted, exn) when wanted = phase -> Atomic.set fault None; raise exn
               | _ -> () in
             let ran = Atomic.make 0 and parked = Atomic.make 0 and unpark = Atomic.make false in
             let state = Mcp_server.create ~phase:Ready ~version:"test" [
                 tool "probe" (fun _ -> Atomic.incr ran; Object []);
                 tool "occupy" (fun _ ->
                     Atomic.incr parked;
                     while not (Atomic.get unpark) do Unix.sleepf 0.001 done;
                     Object [])] in
             let sent = ref [] and lock = Mutex.create () in
             let connection = Mcp_server.connect ~before_handoff state (fun message ->
                 Mutex.protect lock (fun () -> sent := message :: !sent)) in
             let response id =
               let found () = Mutex.protect lock (fun () ->
                   List.find_opt (fun message -> member_opt "id" message = Some (integer id)) !sent) in
               await "no handoff response arrived" (fun () -> Option.is_some (found ()));
               Option.get (found ()) in
             List.iter (fun wanted -> List.iter (fun exn ->
                 let fired = Atomic.make false in
                 let hook phase = if phase = wanted then (Atomic.set fired true; raise exn) in
                 let raised = try
                     Domain_budget.For_test.with_startup hook (fun () -> Mcp_server.handle connection (encode (call 0 "probe")));
                     None
                   with error -> Some error in
                 ensure "worker startup hook was not reached" (Atomic.get fired);
                 if exn = Control_exception.Cancelled || exn = Sys.Break then
                   ensure "startup cancellation/interrupt changed identity" (match raised with Some error -> error == exn | None -> false)
                 else if exn = Out_of_memory || exn = Stack_overflow then
                   ensure "startup exhaustion changed its protocol code"
                     (member "code" (member "error" (response 0)) = integer (-32000))
                 else
                   ensure "a zero-worker queue accepted work after ordinary startup failure"
                     (member "code" (member "structuredContent" (result (Some (response 0)))) = String "capacity");
                 ensure "startup left a tracked call or entered tool work" (Mcp_server.idle connection && Atomic.get ran = 0);
                 Mutex.protect lock (fun () -> sent := []))
                 [Out_of_memory; Stack_overflow; Control_exception.Cancelled; Sys.Break; Failure "startup fault"])
               [Domain_budget.For_test.Before_heap; Before_seed; Before_commit];
             Mcp_server.handle connection (encode (call 0 "probe"));
             ensure "startup refusals poisoned later request admission"
               (member "isError" (result (Some (response 0))) = Bool false);
             await "the startup-reused request stayed registered" (fun () -> Mcp_server.idle connection);
             let response_count id = Mutex.protect lock (fun () ->
                 List.length (List.filter (fun message -> member_opt "id" message = Some (integer id)) !sent)) in
             let next = ref 0 in
             let rejected phase exn arguments =
               incr next; let id = !next in
               let before = Atomic.get ran in
               Atomic.set fault (Some (phase, exn));
               let cancelled = try
                   Mcp_server.handle connection
                     (Graded_wire.Json.encode ~max_bytes:Graded_wire.Limits.agent.max_bytes (call ~arguments id "probe")); false
                 with Control_exception.Cancelled -> true in
               if exn = Control_exception.Cancelled then ensure "prepublication cancellation was swallowed" cancelled
               else ensure "prepublication exhaustion lost its protocol diagnostic"
                   (member "code" (member "error" (response id)) = integer (-32000));
               ensure "failed handoff published a call or ran its tool"
                 (Mcp_server.idle connection && Atomic.get ran = before);
               (* The rejected request ID was never registered. *)
               Mcp_server.handle connection (encode (call id "probe"));
               await "request ID could not be reused after refusal" (fun () -> Atomic.get ran = before + 1);
               await "reused request did not finish" (fun () -> Mcp_server.idle connection) in
             List.iter (fun phase -> List.iter (fun exn -> rejected phase exn (Object []))
                 [Out_of_memory; Stack_overflow; Control_exception.Cancelled])
               [Mcp_server.Register_call; Mcp_server.Enqueue_task];
             (* More than the entire 64 MiB queue allowance passes through
                failed admissions; none of these bytes may stay reserved. *)
             let arguments = Object ["payload", String (String.make (8 * 1024 * 1024) 'x')] in
             for _ = 1 to 9 do rejected Mcp_server.Enqueue_task Out_of_memory arguments done;
             List.iter (fun exn ->
                 incr next; let id = !next in
                 let before = Atomic.get ran in
                 Atomic.set fault (Some (Mcp_server.Take_task, exn));
                 Mcp_server.handle connection (encode (call id "probe"));
                 ensure "a retried take did not produce its normal result"
                   (member "isError" (result (Some (response id))) = Bool false);
                 await "failed take stranded its tracked call" (fun () -> Mcp_server.idle connection);
                 ensure "failed take executed its tool more than once" (Atomic.get ran = before + 1))
               [Out_of_memory; Stack_overflow; Control_exception.Cancelled];
             List.iter (fun exn ->
                 incr next; let id = !next in
                 let before = Atomic.get ran in
                 Atomic.set fault (Some (Mcp_server.Run_task, exn));
                 Mcp_server.handle connection (encode (call id "probe"));
                 let answer = response id in
                 ensure "accepted setup failure lost its response"
                   (match exn with
                    | Control_exception.Cancelled -> member "code" (member "error" answer) = integer (-32800)
                    | _ ->
                        let expected = match exn with Out_of_memory -> "resource.memory_exhausted"
                          | Stack_overflow -> "resource.stack_exhausted" | _ -> "operation.failed" in
                        member "code" (member "structuredContent" (result (Some answer))) = String expected);
                 await "task setup failure stranded its call" (fun () -> Mcp_server.idle connection);
                 ensure "a setup failure answered more than once" (response_count id = 1);
                 ensure "a failed setup executed the tool" (Atomic.get ran = before);
                 (* The exact old request ID is reusable after setup failed. *)
                 Mcp_server.handle connection (encode (call id "probe"));
                 await "reused request never received its own response" (fun () -> response_count id = 2);
                 ensure "setup failure prevented later responses on the connection"
                   (member "isError" (result (Some (response id))) = Bool false);
                 await "the reused request ID stayed owned" (fun () -> Mcp_server.idle connection))
               [Out_of_memory; Stack_overflow; Control_exception.Cancelled; Refusal.Refused {origin = Refusal.Not_applicable; reason = "setup fault"}];
             let fill () =
               for index = 1 to Domain_budget.call_workers do
                 Mcp_server.handle connection (encode (call (100 + index) "occupy"))
               done;
               await "handoff exhaustion lost a worker"
                 (fun () -> Atomic.get parked = Domain_budget.call_workers) in
             Fun.protect ~finally:(fun () -> Atomic.set unpark true) fill;
             await "workers failed to drain after handoff faults" (fun () -> Mcp_server.idle connection);
             let before = Atomic.get ran in
             Atomic.set fault (Some (Mcp_server.Run_task, Sys.Break));
             Mcp_server.handle connection (encode (call 500 "probe"));
             await "the setup interrupt never ran" (fun () -> Atomic.get fault = None);
             ensure "setup interruption did not reach the connection's shutdown boundary"
               (try Mcp_server.disconnect connection; false with Sys.Break -> true);
             ensure "setup interruption executed the tool" (Atomic.get ran = before))));

  run "exhausted response sends finish calls and preserve every permanent worker" (fun () ->
      (* Fork before this executable starts its worker pool: a regression's
         lost worker or unfinished call cannot hang the remaining tests. *)
      check "transport exhaustion preserves connection liveness and pool capacity" (succeeds_in_child [] (fun () ->
             let ensure message condition = if not condition then failwith message in
             let await message predicate =
               let deadline = patient_deadline () in
               while not (predicate ()) do
                 if Deadline.expired deadline then failwith message;
                 Unix.sleepf 0.001
               done in
             let weak = Weak.create 1 in
             let cancellations = Weak.create 4 and tokens = Weak.create 4 in
             let progress_fault = Atomic.make None in
             let parked = Atomic.make 0 and unpark = Atomic.make false in
             let state = Mcp_server.create ~phase:Ready ~version:"test" [
                 tool "probe" (fun arguments ->
                     if member_opt "payload" arguments <> None then Weak.set weak 0 (Some arguments);
                     Object []);
                 tool "scoped" (fun arguments ->
                     let index = as_integer (member "index" arguments) in
                     Weak.set cancellations index (Some (Mcp_server.request_cancellation ()));
                     Mcp_server.report_progress "scoped progress";
                     Object []);
                 tool "occupy" (fun _ ->
                     Atomic.incr parked;
                     while not (Atomic.get unpark) do Unix.sleepf 0.001 done;
                     Object [])] in
             let sent = ref [] and lock = Mutex.create () in
             let fault = Atomic.make None in
             let connection = Mcp_server.connect state (fun message ->
                 (* Exercise the response-sending callback, including its
                    actual encoder, rather than raising inside the tool. *)
                 ignore (Mcp_server.encoded message);
                 if member_opt "method" message = Some (String "notifications/progress") then (
                   let token = member "progressToken" (member "params" message) in
                   let index = Char.code (as_string token).[0] - Char.code '0' in
                   Weak.set tokens index (Some token);
                   match Atomic.exchange progress_fault None with Some exn -> raise exn | None -> ())
                 else match Atomic.get fault with
                 | Some (exn, repeat) ->
                     if not repeat then Atomic.set fault None;
                     raise exn
                 | None -> Mutex.protect lock (fun () -> sent := message :: !sent)) in
             let response id =
               let found () = Mutex.protect lock (fun () ->
                   List.find_opt (fun message -> member_opt "id" message = Some (integer id)) !sent) in
               await "response never arrived after send failure" (fun () -> Option.is_some (found ()));
               Option.get (found ()) in
             List.iteri (fun index (exn, expected) ->
                 let id = 10 * index + 1 in
                 Atomic.set fault (Some (exn, false));
                 Mcp_server.handle connection (encode (call ~arguments:(Object ["payload", String (String.make 100000 'x')]) id "probe"));
                 ensure "the compact fallback keeps the exhausted resource's code"
                   (member "code" (member "structuredContent" (result (Some (response id)))) = String expected);
                 await "the exhausted send left its call owned" (fun () -> Mcp_server.idle connection);
                 Mcp_server.handle connection (encode (call (id + 1) "probe"));
                 ensure "the connection cannot serve a subsequent call" (member "isError" (result (Some (response (id + 1)))) = Bool false);
                 await "the subsequent call did not finish" (fun () -> Mcp_server.idle connection))
               [Out_of_memory, "resource.memory_exhausted"; Stack_overflow, "resource.stack_exhausted"];
             (* Even a sender refusing both the original and compact failure
                must not leave a call, payload or worker behind. *)
             Atomic.set fault (Some (Out_of_memory, true));
             Mcp_server.handle connection (encode (call 30 "probe"));
             await "repeated exhausted sends left the connection busy" (fun () -> Mcp_server.idle connection);
             Atomic.set fault None;
             (try raise Exit with Exit -> ());
             Gc.full_major (); Gc.full_major ();
             ensure "exhausted sends retained their completed request payload" (not (Weak.check weak 0));
             List.iteri (fun index (exn, expected) ->
                 let id = 40 + index in
                 Atomic.set progress_fault (Some exn);
                 let request = call ~arguments:(Object ["index", integer index]) id "scoped" in
                 let fields = as_object request in
                 let params = as_object (member "params" request) in
                 let token = String (string_of_int index ^ String.make 100000 'p') in
                 let request = Object (("params", Object (("_meta", Object ["progressToken", token]) :: params))
                                       :: List.remove_assoc "params" fields) in
                 Mcp_server.handle connection (encode request);
                 let answer = response id in
                 ensure "progress failures preserve their external error code"
                   (match expected with
                    | None -> member "code" (member "error" answer) = integer (-32800)
                    | Some code -> member "code" (member "structuredContent" (result (Some answer))) = String code);
                 await "progress failure left the tracked call owned" (fun () -> Mcp_server.idle connection))
               [Out_of_memory, Some "resource.memory_exhausted";
                Stack_overflow, Some "resource.stack_exhausted";
                Control_exception.Cancelled, None; Not_found, Some "internal.exception"];
             (try raise Exit with Exit -> ());
             let clear () =
               Gc.full_major ();
               let rec gone index = index = 4 ||
                 (not (Weak.check cancellations index) && not (Weak.check tokens index) && gone (index + 1)) in
               gone 0 in
             await "request-local cancellation/progress callbacks survived completed calls" clear;
             let fill () =
               for index = 1 to Domain_budget.call_workers do
                 Mcp_server.handle connection (encode (call (100 + index) "occupy"))
               done;
               await "response exhaustion reduced the worker pool's capacity"
                 (fun () -> Atomic.get parked = Domain_budget.call_workers) in
             Fun.protect ~finally:(fun () -> Atomic.set unpark true) fill;
             await "the full worker pool failed to drain" (fun () -> Mcp_server.idle connection);
             Mcp_server.disconnect connection;
             (* An interrupt from the transport follows the same deliberate
                shutdown path as an interrupt from a tool. *)
             let sent_interrupt = Atomic.make false in
             let interrupted = Mcp_server.connect (ready ()) (fun _ ->
                 Atomic.set sent_interrupt true; raise Sys.Break) in
             Mcp_server.handle interrupted (encode (call 1 "count"));
             await "the transport interrupt did not occur" (fun () -> Atomic.get sent_interrupt);
             ensure "a transport interrupt did not reach disconnection"
               (try Mcp_server.disconnect interrupted; false with Sys.Break -> true))));

  run "a fault in a tool is a failed tool result with a stable code" (fun () ->
      let state = ready () in
      let violated = result (Mcp_server.receive state (call 1 "violate")) in
      check "a broken invariant fails the call" (member "isError" violated = Bool true);
      check_eq "its value carries the internal code and the description" ~show:encode failure
        (member "structuredContent" violated);
      check_eq "its text is the same value" ~show:encode failure
        (Graded_wire.Json.parse (as_string (member "text" (List.hd (as_array (member "content" violated))))));
      check_eq "any other unexpected exception is internal too" ~show:encode
        (Object ["code", String "internal.exception"; "outcome", String "defect"; "error", String "Not_found"])
        (member "structuredContent" (result (Mcp_server.receive state (call 2 "unexpected"))));
      check_eq "a misused function is a fault, not an invalid argument" ~show:Fun.id "internal.exception"
        (as_string (member "code" (member "structuredContent" (result (Mcp_server.receive state (call 5 "misuse"))))));
      check_eq "a refusal is not internal" ~show:encode (Object ["code", String "operation.failed"; "outcome", String "failed"; "error", String "an injected refusal"])
        (member "structuredContent" (result (Mcp_server.receive state (call 3 "refuse"))));
      check_eq "a procedure's fault is internal" ~show:encode
        (Object ["code", String "internal.exception"; "outcome", String "defect"; "error", String "arith: an injected fault"])
        (member "structuredContent" (result (Mcp_server.receive state (call 6 "fault"))));
      check "the session keeps serving" (Mcp_server.receive state (Object [
          "jsonrpc", String "2.0"; "id", integer 4; "method", String "ping"]) <> None);
      check "a request of another protocol is an invalid request"
        (match Mcp_server.receive state (Object ["jsonrpc", String "1.0"; "id", integer 6; "method", String "ping"]) with
         | Some answer -> member "code" (member "error" answer) = integer (-32600)
         | None -> false));

  run "the negotiated protocol decides whether results carry structured content" (fun () ->
      let session version =
        let state = Mcp_server.create ~load ~version:"test" tools in
        let initialized = result (Mcp_server.receive state (Object [
            "jsonrpc", String "2.0"; "id", integer 1; "method", String "initialize";
            "params", Object ["protocolVersion", String version; "capabilities", Object []]])) in
        ignore (Mcp_server.receive state (Object ["jsonrpc", String "2.0"; "method", String "notifications/initialized"]));
        let listed = as_array (member "tools" (result (Mcp_server.receive state (Object [
            "jsonrpc", String "2.0"; "id", integer 2; "method", String "tools/list"])))) in
        initialized, listed, result (Mcp_server.receive state (call 3 "refuse")) in
      let initialized, listed, refused = session "2024-11-05" in
      check "an older client is answered in its own version" (member "protocolVersion" initialized = String "2024-11-05");
      check "the tools capability announces list changes"
        (member "listChanged" (member "tools" (member "capabilities" initialized)) = Bool true);
      check "before 2025-06-18 no tool declares an output schema"
        (List.for_all (fun tool -> member_opt "outputSchema" tool = None) listed);
      check "before 2025-06-18 a result is its text alone"
        (member_opt "structuredContent" refused = None && member "isError" refused = Bool true);
      let _, listed, refused = session "2025-06-18" in
      check "from 2025-06-18 every tool declares its output schema"
        (List.for_all (fun tool -> member_opt "outputSchema" tool <> None) listed);
      check "from 2025-06-18 a result carries structured content" (member_opt "structuredContent" refused <> None));

  run "every failure code reads back from its one spelling" (fun () ->
      let module Code = Tool_failure.Code in
      let spellings = List.map Code.to_string Code.all in
      check "no two codes share a spelling" (List.length (List.sort_uniq compare spellings) = List.length spellings);
      check "each spelling reads back as its code" (List.for_all (fun code -> Code.of_string (Code.to_string code) = code) Code.all);
      check "any other text is a diagnostic's code" (Code.of_string "proof.failed" = Code.Diagnostic "proof.failed"));
  run "initialization and logging requests follow the protocol" (fun () ->
      let code answer = match answer with
        | Some answer -> member_opt "code" (member "error" answer)
        | None -> None in
      let initialize params = Mcp_server.receive (Mcp_server.create ~load ~version:"test" tools)
          (Object ["jsonrpc", String "2.0"; "id", integer 1; "method", String "initialize"; "params", Object params]) in
      check "initialize without a protocol version is refused as invalid parameters"
        (code (initialize ["capabilities", Object []]) = Some (integer (-32602))
         && code (initialize ["protocolVersion", integer 2025]) = Some (integer (-32602)));
      check "a version that needs JSON-RPC batches is answered with the latest instead"
        (member "protocolVersion" (result (initialize ["protocolVersion", String "2025-03-26"])) = String "2025-11-25");
      let state = ready () in
      let set_level id level = Mcp_server.receive state
          (Object ["jsonrpc", String "2.0"; "id", integer id; "method", String "logging/setLevel";
                   "params", Object ["level", level]]) in
      check "the advertised logging capability accepts a level" (result (set_level 2 (String "error")) = Object []);
      check "an unknown level is refused as invalid parameters"
        (code (set_level 3 (String "loud")) = Some (integer (-32602)) && code (set_level 4 Null) = Some (integer (-32602)));
      check "a level admits the messages at least as severe"
        (Mcp_server.logs ~level:"warning" "error" && Mcp_server.logs ~level:"warning" "warning"
         && not (Mcp_server.logs ~level:"error" "warning")));

  run "an unknown method is answered as not found" (fun () ->
      check_eq "the reply names the method under -32601" ~show:(fun reply -> Option.fold ~none:"none" ~some:encode reply)
        (Some (Mcp_server.error (integer 5) (-32601) "Unknown method: tools/frobnicate"))
        (Mcp_server.receive (ready ()) (Object ["jsonrpc", String "2.0"; "id", integer 5; "method", String "tools/frobnicate"])));

  run "an exhausted resource, memory among them, is confined to its call, and an interrupt propagates" (fun () ->
      let state = ready () in
      let failed id name = result (Mcp_server.receive state (call id name)) in
      check_eq "an exhausted budget is a failed result under the budget's code" ~show:encode budget
        (member "structuredContent" (failed 1 "exhaust"));
      let overflowed = failed 2 "overflow" in
      check "a stack overflow fails the call" (member "isError" overflowed = Bool true);
      check_eq "a stack overflow is a failed result under the stack's code" ~show:encode stack
        (member "structuredContent" overflowed);
      check_eq "the session serves the next call" ~show:encode failure (member "structuredContent" (failed 3 "violate"));
      check "cancellation propagates" (match Mcp_server.receive state (call 4 "cancel") with
          | _ -> false | exception Control_exception.Cancelled -> true);
      check_eq "running out of memory is a retryable failed result under the memory's code" ~show:encode memory
        (member "structuredContent" (failed 5 "memory"));
      check_eq "the session serves the call after it" ~show:encode budget (member "structuredContent" (failed 6 "exhaust"));
      check "an interrupt propagates" (match Mcp_server.receive state (call 7 "interrupt") with
          | _ -> false | exception Sys.Break -> true));

  run "a call's domain answers cancellation as such, confines memory, and re-raises an interrupt" (fun () ->
      let connection, response, _ = serve () in
      Mcp_server.handle connection (encode (call 1 "cancel"));
      check_eq "a cancelled call is answered as cancelled, not as an internal error" ~show:encode (integer (-32800))
        (member "code" (member "error" (response 1)));
      Mcp_server.handle connection (encode (call 2 "overflow"));
      check_eq "a stack overflow on a call's domain is a failed result" ~show:encode stack
        (member "structuredContent" (result (Some (response 2))));
      Mcp_server.handle connection (encode (call 3 "violate"));
      check_eq "the server answers the next call" ~show:encode failure
        (member "structuredContent" (result (Some (response 3))));
      Mcp_server.handle connection (encode (call 4 "memory"));
      check_eq "running out of memory on a call's domain fails that call alone" ~show:encode memory
        (member "structuredContent" (result (Some (response 4))));
      Mcp_server.handle connection (encode (call 5 "violate"));
      check_eq "the connection answers the call after it" ~show:encode failure
        (member "structuredContent" (result (Some (response 5))));
      Mutex.protect interrupt_lock (fun () -> interrupt_begun := false);
      Mcp_server.handle connection (encode (call 6 "interrupt"));
      await_interrupt ();
      check "an interrupt reaches the code that joins the call"
        (match Mcp_server.disconnect connection with () -> false | exception Sys.Break -> true));

  run "an idle connection releases completed request arguments" (fun () ->
      let weak = Weak.create 1 in
      let sent = Atomic.make false in
      let state = Mcp_server.create ~phase:Ready ~version:"test"
          [tool "retain" (fun arguments -> Weak.set weak 0 (Some arguments); Object [])] in
      let connection = Mcp_server.connect state (fun _ -> Atomic.set sent true) in
      Mcp_server.handle connection (encode (call ~arguments:(Object ["payload", String (String.make 100_000 'x')]) 1 "retain"));
      let deadline = patient_deadline () in
      while not (Atomic.get sent) && not (Deadline.expired deadline) do Unix.sleepf 0.001 done;
      let rec collect attempts =
        Gc.full_major ();
        if attempts > 0 && Weak.check weak 0 then (Unix.sleepf 0.001; collect (attempts - 1)) in
      collect 10;
      check "finished payload is collectible without another request" (not (Weak.check weak 0));
      Mcp_server.disconnect connection);

  (* A served connection over a socket pair, whose client reads only when
     the test asks. *)
  let served tools =
    let server, client = Unix.socketpair ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
    let input = Unix.in_channel_of_descr server and output = Unix.out_channel_of_descr (Unix.dup ~cloexec:true server) in
    let ended = Atomic.make false in
    let domain = Domain_budget.spawn (fun () ->
        Fun.protect ~finally:(fun () -> close_in_noerr input; close_out_noerr output; Atomic.set ended true) (fun () ->
            Mcp_server.serve (Mcp_server.create ~phase:Ready ~version:"test" tools) input output)) in
    client, ended, domain in
  let request client id name =
    let text = encode (call id name) ^ "\n" in
    try ignore (Unix.write_substring client text 0 (String.length text))
    with Unix.Unix_error ((Unix.EPIPE | Unix.ECONNRESET), _, _) -> () in
  let read_answers client count =
    let buffer = Buffer.create 4096 and chunk = Bytes.create 65536 and answers = ref 0 in
    let deadline = patient_deadline () in
    while !answers < count do
      if Deadline.expired deadline then failwith "the served connection stopped answering";
      let ready, _, _ = Unix.select [client] [] [] 0.02 in
      if ready <> [] then (
        let read = Unix.read client chunk 0 (Bytes.length chunk) in
        if read = 0 then failwith "the served connection closed before answering";
        for index = 0 to read - 1 do
          if Bytes.get chunk index = '\n' then (
            if member_opt "result" (Graded_wire.Limits.(parse agent) (Buffer.contents buffer)) <> None then incr answers;
            Buffer.clear buffer)
          else Buffer.add_char buffer (Bytes.get chunk index)
        done)
    done in

  run "a client that pauses reading holds no call worker and keeps its session" (fun () ->
      (* Every worker the lone connection may use sends a reply larger than
         the socket buffers, twice over, while its client reads nothing. A
         worker waiting for the client could not take the second round. *)
      let rounds = Domain_budget.calls_per_connection in
      let finished = Atomic.make 0 and payload = String.make (max 65536 (Mcp_transport.output_limit / (6 * rounds))) 'x' in
      let client, ended, domain = served [tool "large" (fun _ -> Atomic.incr finished; Object ["payload", String payload])] in
      Fun.protect ~finally:(fun () -> Unix.close client; Domain.join domain) (fun () ->
          let await total =
            let deadline = patient_deadline () in
            while Atomic.get finished < total do
              if Deadline.expired deadline then failwith "a paused client held the call workers";
              Unix.sleepf 0.001
            done in
          for id = 1 to rounds do request client id "large" done;
          await rounds;
          (* Finished calls leave the connection's allowance before the next. *)
          let deadline = patient_deadline () in
          let rec admit id =
            if id <= 2 * rounds then (
              request client id "large";
              let target = id in
              while Atomic.get finished < target do
                if Deadline.expired deadline then failwith "a paused client's calls were never admitted again";
                Unix.sleepf 0.001
              done;
              admit (id + 1)) in
          admit (rounds + 1);
          check "the paused session is still open" (not (Atomic.get ended));
          read_answers client (2 * rounds);
          check "every queued reply reaches the client once it reads" (not (Atomic.get ended))));

  run "a result beyond the transport limit is cut short and says so, not replaced by a failure" (fun () ->
      let rows = Array (List.init 20_000 (fun index -> String (Printf.sprintf "%05d %s" index (String.make 400 'x')))) in
      let state = Mcp_server.create ~phase:Ready ~version:"test" [
          tool "wide" (fun _ -> Object ["rows", rows; "kept", String "small"]);
          tool "deep" (fun _ -> Object ["nest", List.fold_left (fun inner _ -> Array [inner]) Null (List.init 200 Fun.id)])] in
      let answer name = result (Mcp_server.receive state (call 1 name)) in
      let wide = answer "wide" in
      let value = member "structuredContent" wide in
      check "the cut result is still a success" (member "isError" wide = Bool false);
      check "its other fields are intact and the array is shorter"
        (member "kept" value = String "small" && List.length (as_array (member "rows" value)) = 2000);
      check "the note names the field and how much was omitted"
        (as_array (member "truncated" value) = [String "rows: 18000 of 20000 items omitted"]);
      check "the text copy is the same value" (parse (as_string (member "text" (List.hd (as_array (member "content" wide))))) = value);
      let deep = answer "deep" in
      check "a value no cutting makes encodable still fails as unencodable"
        (member "isError" deep = Bool true && member "code" (member "structuredContent" deep) = String "response.unencodable"));

  run "a client that leaves too much output unread is disconnected" (fun () ->
      let payload = String.make (Mcp_server.result_limit - 1024) 'y' and finished = Atomic.make 0 in
      let client, ended, domain = served [tool "huge" (fun _ -> Atomic.incr finished; Object ["payload", String payload])] in
      Fun.protect ~finally:(fun () -> Unix.close client; Domain.join domain) (fun () ->
          (* Each reply carries its value twice, so a handful exceed the limit.
             One call at a time stays within any connection's allowance. *)
          let replies = 1 + Mcp_transport.output_limit / (2 * Mcp_server.result_limit) in
          let deadline = patient_deadline () in
          for id = 1 to replies do
            if not (Atomic.get ended) then (
              request client id "huge";
              while Atomic.get finished < id && not (Atomic.get ended) do
                if Deadline.expired deadline then failwith "the huge replies were never produced";
                Unix.sleepf 0.001
              done;
              Unix.sleepf 0.01)
          done;
          while not (Atomic.get ended) do
            if Deadline.expired deadline then failwith "unread output beyond the limit kept the connection open";
            Unix.sleepf 0.005
          done;
          check "the bounded output queue ends a connection whose client stopped reading" (Atomic.get ended)));

  run "a connection whose responses cannot be written reports it once, however many calls were outstanding" (fun () ->
      let lines = ref [] and lock = Mutex.create () in
      let capture line = Mutex.protect lock (fun () -> lines := line :: !lines) in
      Stderr_line.with_sink capture (fun () ->
          let state = Mcp_server.create ~phase:Ready ~version:"test" [tool "quick" (fun _ -> Object [])] in
          let connection = Mcp_server.connect state (fun _ -> raise (Sys_error "the client closed the connection")) in
          for id = 1 to 8 do Mcp_server.handle connection (encode (call id "quick")) done;
          let deadline = patient_deadline () in
          while not (Mcp_server.idle connection) do
            if Deadline.expired deadline then failwith "the calls never finished";
            Unix.sleepf 0.001
          done;
          Mcp_server.disconnect connection);
      check "one line says why, whatever the number of calls"
        (match !lines with
         | [line] -> contains line "the client closed the connection"
         | _ -> false));

  run "disconnecting gives up on a call that ignores its cancellation, and says so" (fun () ->
      let started = Atomic.make false and release = Atomic.make false in
      let lines = ref [] and lock = Mutex.create () in
      let capture line = Mutex.protect lock (fun () -> lines := line :: !lines) in
      let state = Mcp_server.create ~phase:Ready ~version:"test" [
          tool "stubborn" (fun _ ->
              Atomic.set started true;
              while not (Atomic.get release) do Unix.sleepf 0.001 done;
              Object [])] in
      let connection = Mcp_server.connect state ignore in
      Fun.protect ~finally:(fun () -> Atomic.set release true) (fun () ->
          Mcp_server.handle connection (encode (call 1 "stubborn"));
          let deadline = patient_deadline () in
          while not (Atomic.get started) do
            if Deadline.expired deadline then failwith "the stubborn call never started";
            Unix.sleepf 0.001
          done;
          Stderr_line.with_sink capture (fun () -> Mcp_server.disconnect ~seconds:0.2 connection);
          (* The call runs until it is released below, so returning at all
             is what shows that the disconnect stopped waiting for it. *)
          check "the disconnect returns although the call still runs" (not (Mcp_server.idle connection));
          check "a line on standard error names the abandoned call"
            (match !lines with [line] -> contains line "1 tool call did not stop" | _ -> false)));

  run "queued protocol output is charged to one allowance for the process, and uncharged when its connection ends" (fun () ->
      let payload = String.make (3 * 1024 * 1024 / 2) 'z' and finished = Atomic.make 0 in
      let tools = [tool "big" (fun _ -> Atomic.incr finished; Object ["payload", String payload])] in
      check "the charge starts empty" (Mcp_transport.queued_output_bytes () = 0);
      (* A reply carries its value twice, so about 3 MiB each, within the
         connection's own limit but not the process's 5 MiB. *)
      Mcp_transport.with_process_output_limit (5 * 1024 * 1024) (fun () ->
          let client, ended, domain = served tools in
          Fun.protect ~finally:(fun () -> Unix.close client; Domain.join domain) (fun () ->
              let deadline = patient_deadline () in
              for id = 1 to 2 do
                if not (Atomic.get ended) then (
                  request client id "big";
                  while Atomic.get finished < id && not (Atomic.get ended) do
                    if Deadline.expired deadline then failwith "the large replies were never produced";
                    Unix.sleepf 0.001
                  done;
                  Unix.sleepf 0.05)
              done;
              while not (Atomic.get ended) do
                if Deadline.expired deadline then failwith "output beyond the process allowance kept the connection open";
                Unix.sleepf 0.005
              done;
              check "a client's unread output is cut off by the process allowance, well within its own limit"
                (Atomic.get ended && 2 * 3 * 1024 * 1024 < Mcp_transport.output_limit)));
      check "an ended connection leaves nothing charged" (Mcp_transport.queued_output_bytes () = 0));

  run "stopped line readers return with idle-open or partial input" (fun () ->
      List.iter (fun partial ->
          let reader, writer = Unix.pipe ~cloexec:true () in
          let input = Unix.in_channel_of_descr reader in
          let stopped = Atomic.make false and begun = Atomic.make false and finished = Atomic.make false in
          let delivered = Atomic.make false and lines = ref [] in
          let worker = Graded.Domain_budget.spawn (fun () ->
              Atomic.set begun true;
              match Mcp_transport.read_lines ~stopped:(fun () -> Atomic.get stopped) input (fun line ->
                  lines := line :: !lines; Atomic.set delivered true) with
              | () -> Atomic.set finished true
              | exception error -> Atomic.set finished true; raise error) in
          Fun.protect ~finally:(fun () ->
              Atomic.set stopped true; Unix.close writer; Domain.join worker; close_in_noerr input) (fun () ->
              if partial then ignore (Unix.write_substring writer "first\nunfinished" 0 16);
              let deadline = patient_deadline () in
              while not (Atomic.get begun) || partial && not (Atomic.get delivered) do
                if Deadline.expired deadline then failwith "the optional reader never consumed its first line";
                Unix.sleepf 0.001
              done;
              Atomic.set stopped true;
              while not (Atomic.get finished) do
                if Deadline.expired deadline then failwith "the reader remained blocked on still-open stdin";
                Unix.sleepf 0.001
              done;
              check "a stop neither needs EOF nor delivers a partial line"
                (List.rev !lines = if partial then [Mcp_transport.Line "first"] else []))) [false; true]);

  run "optional stop preserves buffered-channel data and suppresses later complete lines" (fun () ->
      let reader, writer = Unix.pipe ~cloexec:true () in
      let input = Unix.in_channel_of_descr reader in
      Fun.protect ~finally:(fun () -> Unix.close writer; close_in_noerr input) (fun () ->
          ignore (Unix.write_substring writer "xbuffered\nsecond\n" 0 17);
          check "the channel has prefetched beyond the descriptor read" (input_char input = 'x');
          let stopped = ref false and lines = ref [] in
          Mcp_transport.read_lines ~stopped:(fun () -> !stopped) input (fun line -> lines := line :: !lines; stopped := true);
          check "prefetched bytes are delivered before any descriptor readiness wait"
            (!lines = [Mcp_transport.Line "buffered"])));

  run "optional nonblocking readers preserve EOF tails and tolerate interrupted waits" (fun () ->
      let reader, writer = Unix.pipe ~cloexec:true () in
      let input = Unix.in_channel_of_descr reader in
      ignore (Unix.write_substring writer "tail" 0 4); Unix.close writer;
      let lines = ref [] in
      Mcp_transport.read_lines ~stopped:(fun () -> false) input (fun line -> lines := line :: !lines);
      close_in_noerr input;
      check "ordinary EOF still delivers the final unterminated line" (!lines = [Mcp_transport.Line "tail"]);
      let reader, writer = Unix.pipe ~cloexec:true () in
      let input = Unix.in_channel_of_descr reader and stopped = Atomic.make false in
      let previous = Sys.signal Sys.sigusr1 (Sys.Signal_handle (fun _ -> Atomic.set stopped true)) in
      let sender = Graded.Domain_budget.spawn (fun () -> Unix.sleepf 0.01; Unix.kill (Unix.getpid ()) Sys.sigusr1) in
      Fun.protect ~finally:(fun () -> Domain.join sender; Sys.set_signal Sys.sigusr1 previous; Unix.close writer; close_in_noerr input)
        (fun () ->
           Mcp_transport.read_lines ~stopped:(fun () -> Atomic.get stopped) input (fun _ -> failwith "idle signal fixture delivered data");
           check "an interrupted idle wait observes stop without an input byte" (Atomic.get stopped)));

  run "chunked lines preserve boundaries and recover after oversized input" (fun () ->
      let path = Filename.temp_file "graded-lines-" ".json" in
      Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
          Out_channel.with_open_bin path (fun output ->
              output_string output (String.make 9000 'a' ^ "\n");
              output_string output (String.make (Graded_wire.Limits.agent.max_bytes + 1) 'b' ^ "\nlast"));
          let lines = ref [] in
          In_channel.with_open_bin path (fun input -> Mcp_transport.read_lines input (fun line -> lines := line :: !lines));
          check "all complete and final lines are delivered" (List.rev !lines =
              [Mcp_transport.Line (String.make 9000 'a'); Oversized; Line "last"])));

  run "a prompt call answers while every call worker is busy, and is refused at once when no prompt worker is free" (fun () ->
      let per = Domain_budget.calls_per_connection in
      let busy = List.init (Domain_budget.call_workers / per) (fun _ ->
          let connection, response, _ = serve () in
          for id = 1 to per do Mcp_server.handle connection (encode (call id "hold")) done;
          connection, response) in
      (* Every call worker now holds a call, and the next waits in the queue. *)
      let queued, queued_response, queued_answered = serve () in
      Mcp_server.handle queued (encode (call 1 "hold"));
      let polling, polling_response, _ = serve () in
      Mcp_server.handle polling (encode (call 1 "prompt"));
      let answered = polling_response 1 in
      check "the prompt call is answered while every call worker is busy"
        (Option.is_none (member_opt "error" answered) && member "isError" (member "result" answered) = Bool false);
      check "the call queued for a call worker has not run" (not (queued_answered 1));
      (* Each prompt worker holds a prompt call: the next finds none free and
         is refused at once, never queued. *)
      let holders = List.init Domain_budget.prompt_workers (fun _ ->
          let connection, response, _ = serve () in
          Mcp_server.handle connection (encode (call ~arguments:(Object ["hold", Bool true]) 1 "prompt"));
          connection, response) in
      Mcp_server.handle polling (encode (call 2 "prompt"));
      let refused = member "result" (polling_response 2) in
      check "a prompt call none is free for is a failed tool result" (member "isError" refused = Bool true);
      let value = member "structuredContent" refused in
      check_eq "it is refused for capacity" ~show:encode (String "capacity") (member "code" value);
      check_eq "it may be retried" ~show:encode (Bool true) (member "retryable" value);
      check_eq "it names the prompt workers" ~show:Fun.id
        (Printf.sprintf "All %d workers serving polls, cancellations, releases and status are busy; retry shortly"
           Domain_budget.prompt_workers)
        (as_string (member "error" value));
      release_held ();
      List.iter (fun (_, response) -> ignore (response 1)) holders;
      List.iter (fun (_, response) -> for id = 1 to per do ignore (response id) done) busy;
      ignore (queued_response 1);
      List.iter (fun (connection, _) -> Mcp_server.disconnect connection)
        ((queued, queued_response) :: (polling, polling_response) :: holders @ busy));

  run "tool calls share a fixed pool of workers, queueing a call none is free for" (fun () ->
      let succeeded response = Option.is_none (member_opt "error" response)
                               && member "isError" (member "result" response) = Bool false in
      (* The message of a call refused for capacity, which the client may retry. *)
      let refused response =
        let result = member "result" response in
        let value = member "structuredContent" result in
        check "a refused call is a failed tool result" (member "isError" result = Bool true);
        check_eq "a refused call has the capacity code" ~show:encode (String "capacity") (member "code" value);
        check_eq "a refused call may be retried" ~show:encode (Bool true) (member "retryable" value);
        check_eq "a refused call carries the server's load" ~show:encode (load ()) (member "load" value);
        as_string (member "error" value) in
      let per = Domain_budget.calls_per_connection in
      let busy = List.init (Domain_budget.call_workers / per) (fun _ ->
          let connection, response, _ = serve () in
          for id = 1 to per do Mcp_server.handle connection (encode (call id "park")) done;
          connection, response, per) in
      let waiting, waiting_response, waiting_answered = serve () in
      Mcp_server.handle waiting (encode (counting 1));
      let since_queued = Deadline.start () in
      Mcp_server.handle waiting (encode (counting 2));
      Mcp_server.handle waiting (encode (cancellation 2));
      check "queued calls do not run while every worker is busy"
        (Mutex.protect counted_lock (fun () -> !counted = []));
      (* Byte admission is independent of the number of queued calls. These
         payloads stay parked behind the busy workers, then are withdrawn. *)
      let payload = String.make (9 * 1024 * 1024) 'x' in
      let large = List.init 8 (fun _ -> serve ()) in
      List.iter (fun (connection, _, _) ->
          Mcp_server.handle connection (Graded_wire.Json.encode ~max_bytes:Graded_wire.Limits.agent.max_bytes
              (call ~arguments:(Object ["payload", String payload]) 1 "park"))) large;
      let _, byte_response, _ = List.nth large 7 in
      ignore (refused (byte_response 1));
      List.iter (fun (connection, _, _) -> Mcp_server.disconnect connection) large;
      (* Compact arrays allocate a number/string/list node per element after
         parsing. Their resident limit must fire long before wire/count limits. *)
      let numeric = call ~arguments:(Object ["payload", Array (List.init 90_000 (fun _ -> Number "0"))]) 1 "park" in
      let line = encode numeric in
      let storage = retained_bytes ~max_bytes:max_int numeric + 2 * (Sys.word_size / 8) in
      check "the fixture separates decoded storage from encoded length" (storage > 10 * String.length line);
      let fit = (64 * 1024 * 1024) / storage in
      check "the resident bound fires before either independent bound"
        (fit + 1 < Domain_budget.queued_calls / 2 && (fit + 1) * String.length line < 8 * 1024 * 1024);
      let decoded = List.init (fit + 1) (fun _ -> serve ()) in
      List.iter (fun (connection, _, _) -> Mcp_server.handle connection line) decoded;
      let rejected, decoded_response, _ = List.nth decoded fit in
      ignore (refused (decoded_response 1));
      let released, _, _ = List.hd decoded in
      Mcp_server.handle released (encode (cancellation 1));
      (* Cancelled entries are reaped when the same connection receives its
         next call. A new peer can immediately use the freed global storage. *)
      Mcp_server.handle rejected (encode (call ~arguments:(member "arguments" (member "params" numeric)) 2 "park"));
      check "a released resident reservation admits a previously refused call" (not (Mcp_server.idle rejected));
      List.iter (fun (connection, _, _) -> if connection != rejected then Mcp_server.disconnect connection) decoded;
      let remaining = Domain_budget.queued_calls - 2 in
      let fillers = List.init ((remaining + per - 1) / per) (fun index ->
          let connection, response, _ = serve () in
          let calls = min per (remaining - index * per) in
          for id = 1 to calls do Mcp_server.handle connection (encode (call id "park")) done;
          connection, response, calls) in
      let overflow, overflow_response, _ = serve () in
      Mcp_server.handle overflow (encode (call 1 "park"));
      check_eq "a call beyond the queue's bound is refused at once" ~show:Fun.id
        (Printf.sprintf "The server's queue of tool calls is full (count, 64 MiB wire or 64 MiB decoded payload limit): at most %d calls wait for its %d workers; retry when one finishes"
           Domain_budget.queued_calls Domain_budget.call_workers)
        (refused (overflow_response 1));
      let first, first_response, _ = List.hd busy in
      Mcp_server.handle first (encode (call (per + 1) "park"));
      check_eq "a connection has at most its share of calls running or queued" ~show:Fun.id
        (Printf.sprintf "This connection already has %d tool calls running or queued, the most it may; \
                         retry when one finishes" per)
        (refused (first_response (per + 1)));
      let waited_at_least = Deadline.elapsed since_queued in
      open_gate ();
      List.iteri (fun index (_, response, calls) ->
          for id = 1 to calls do
            check (Printf.sprintf "call %d of connection %d runs once a worker is free" id index) (succeeded (response id))
          done) (busy @ fillers);
      check "the queued decoded graph runs once a worker is free" (succeeded (decoded_response 2));
      for id = 3 to fit + 3 do
        Mcp_server.handle rejected (encode (call ~arguments:(member "arguments" (member "params" numeric)) id "park"));
        check "taking a task restores resident storage for later queued graphs" (succeeded (decoded_response id))
      done;
      Mcp_server.disconnect rejected;
      check "the queued call runs once a worker is free" (succeeded (waiting_response 1));
      let ran = Mutex.protect counted_lock (fun () -> !counted) in
      check "the queued call reports the time it waited for a worker"
        (match List.assoc_opt 1 ran with Some waited -> waited >= waited_at_least | None -> false);
      check "a call cancelled while queued never runs" (not (List.mem_assoc 2 ran));
      check "a call cancelled while queued is not answered" (not (waiting_answered 2));
      Mcp_server.handle overflow (encode (call 2 "park"));
      check "a freed worker takes the next call" (succeeded (overflow_response 2));
      List.iter (fun (connection, _, _) -> Mcp_server.disconnect connection)
        ((waiting, waiting_response, 0) :: (overflow, overflow_response, 0) :: busy @ fillers)));
  finish ()
