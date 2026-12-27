(** A bounded real-transport lifecycle regression, not a long-running library
    benchmark: tiny virtual overlays, live jobs, teardown faults and GC roots. *)
open Graded
open Graded_research
open Check
module J = Graded_wire.Json

type client = {input : in_channel; mutable serial : int; chunk : bytes;
               mutable offset : int; mutable count : int}

let read_line client =
  let fd = Unix.descr_of_in_channel client.input and deadline = patient_deadline () in
  let line = Buffer.create 256 in
  let rec next () =
    if client.offset = client.count then (
      if Deadline.expired deadline then failwith "the lifecycle protocol stopped answering";
      if Buffer.length line > 16 * 1024 * 1024 then failwith "the lifecycle response exceeded its wire allowance";
      let ready, _, _ = Unix.select [fd] [] [] 0.02 in
      if ready <> [] then (
        client.count <- Unix.read fd client.chunk 0 (Bytes.length client.chunk);
        client.offset <- 0;
        if client.count = 0 then failwith "the lifecycle protocol closed before answering");
      next ())
    else (
      let byte = Bytes.get client.chunk client.offset in
      client.offset <- client.offset + 1;
      if byte = '\n' then Buffer.contents line else (Buffer.add_char line byte; next ())) in
  next ()

let emit client message =
  let fd = Unix.descr_of_in_channel client.input in
  Mcp_transport.write_all fd (J.encode message ^ "\n");
  Unix.clear_nonblock fd

let request client method_ params =
  client.serial <- client.serial + 1;
  let id = J.integer client.serial in
  emit client (J.Object ["jsonrpc", J.String "2.0"; "id", id;
                        "method", J.String method_; "params", params]);
  let rec receive () =
    let value = J.parse (read_line client) in
    if J.member_opt "id" value = Some id then value else receive () in
  J.member "result" (receive ())

let tool client name arguments =
  let result = request client "tools/call" (J.Object ["name", J.String name; "arguments", arguments]) in
  if J.member "isError" result <> J.Bool false then failwith (J.encode result);
  J.member "structuredContent" result

let connect ~root ~build =
  let fd = match Research_socket.attach ~root ~build with
    | Attached {descriptor = fd; _} -> fd | _ -> failwith "the lifecycle listener did not accept its client" in
  Unix.clear_nonblock fd;
  let client = {input = Unix.in_channel_of_descr fd; serial = 0; chunk = Bytes.create 4096; offset = 0; count = 0} in
  ignore (request client "initialize" (J.Object ["protocolVersion", J.String "2025-06-18";
      "capabilities", J.Object []; "clientInfo", J.Object ["name", J.String "lifecycle"; "version", J.String "1"]]));
  emit client (J.Object ["jsonrpc", J.String "2.0"; "method", J.String "notifications/initialized"]);
  client

let disconnect client =
  let fd = Unix.descr_of_in_channel client.input in
  Unix.shutdown fd Unix.SHUTDOWN_SEND;
  let bytes = Bytes.create 4096 and deadline = patient_deadline () in
  let rec drain () =
    if Deadline.expired deadline then failwith "the lifecycle session failed to retire";
    let ready, _, _ = Unix.select [fd] [] [] 0.02 in
    if ready = [] then drain () else
      match Unix.read fd bytes 0 (Bytes.length bytes) with
      | 0 -> () | _ -> drain () in
  drain ();
  close_in_noerr client.input

(* The tests inject [Out_of_memory] into the end of some sessions, which the
   listener reports on standard error. *)
let () =
  private_sockets ();
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
  reporting ["an agent connection failed: Out of memory"] (fun () ->
  run "checked contexts and cancelled jobs release source generations across socket churn" (fun () ->
      Runtime_memory.configure ~mebibytes:0;
      let root = temporary_directory "graded-lifecycle-soak-" and build = "lifecycle" in
      let base = Foundation.create (Bootstrap.create ()) in
      let authority = Theory_loader.authority base in
      let service = Research_service.create ~jobs:2 ~capacity:4 ~authority ~build ~workspace:(Graded_editor.Workspace.create root) base in
      let rounds = 30 and created = Atomic.make 0 and finished = Atomic.make 0 in
      let sources = Weak.create (2 * (rounds + 1)) and entered = Atomic.make 0 in
      let pinned_signature = Weak.create 1 in
      let inspect_identity generation =
        let read name = if Theory_name.to_string name <> "LifecycleBase" then Error "absent fixture source"
          else match Weak.get sources (2 * generation) with Some source -> Ok source | None -> Error "collected" in
        match Theory_loader.shared_load ~jobs:1 authority ~read (Theory_name.of_string "LifecycleBase") with
        | Error diagnostic -> failwith diagnostic.Diagnostic.message
        | Ok (_, entry) ->
            let signature = Theory.signature entry.theory in
            if generation = 0 then Weak.set pinned_signature 0 (Some signature)
            else (
              let shared = match Weak.get pinned_signature 0 with Some old -> old == signature | None -> false in
              check "documentation-only generations reuse the pinned nominal signature"
                (shared = (generation <= 5));
              if generation <= 5 then check "the unchanged defining command is actually reused"
                  ((Option.get (Theory_loader.checked entry)).reused = 1)) in
      let overlays generation =
        let document engine index name body =
          let source = Source.make ~uri:(Graded_editor.Workspace.uri_of_path (Filename.concat root (name ^ ".grd")))
              ~version:generation ("theory " ^ name ^ " where\n" ^ body ^ "\n/// generation " ^ string_of_int generation ^ " "
                                   ^ String.make 32768 'l' ^ "\nlemma identity: shows ⊤ = ⊤ by refl\n") in
          Weak.set sources (2 * generation + index) (Some source);
          Document_engine.update engine ~name:(Theory_name.of_string name) source in
        (* The first five updates change only documentation: the canonical
           metadata shares the pinned signature. Later updates change the
           definition itself, producing distinct disposable nominal owners.
           Only a theory asked about its commands keeps their results, which
           a later check reuses; one checked only as an import keeps what
           importers read. So each documentation-only generation, the first
           included, is asked about, as an editor's open document is, before
           a context imports it. *)
        let body = if generation <= 5 then "⊤" else
            String.concat " ∧ " (List.init generation (fun _ -> "⊤")) in
        let engine = document (Document_engine.create base) 0 "LifecycleBase"
            ("def witness : prop where witness = " ^ body ^ "\n") in
        let engine = document engine 1 "LifecycleView"
            "import LifecycleBase\ndef echoed : prop where echoed = LifecycleBase.witness\n" in
        Research_service.set_documents service (Document_engine.documents engine) in
      let wrap name call arguments =
        let result = call arguments in
        if name = "graded_context" && Option.is_some (Domain.DLS.get Research_environment.running_job) then (
          Atomic.incr entered;
          while not ((Domain.DLS.get Research_environment.cancellation) ()) do Unix.sleepf 0.001 done;
          raise Search_control.Cancelled);
        result in
      let factory _peer =
        let index = Atomic.fetch_and_add created 1 in
        let owned = Research_service.tools ~wrap service in
        {owned with finish = (fun () ->
             owned.finish ();
             Atomic.incr finished;
             if index > 0 && index mod 5 = 0 then raise Out_of_memory)} in
      let server = Research_socket.listen ~root ~build ~unsaved:Fun.id factory in
      let pinned = ref None in
      Fun.protect ~finally:(fun () ->
          Option.iter disconnect !pinned;
          Research_socket.close server;
          Research_service.close service) (fun () ->
          overlays 0;
          inspect_identity 0;
          let monitor = connect ~root ~build in
          pinned := Some monitor;
          let anchor = tool monitor "graded_context" (J.Object ["theory", J.String "LifecycleView"]) in
          let inspect () = tool monitor "graded_inspect"
              (J.Object ["view", J.String "facts"; "handle", J.member "context" anchor;
                         "query", J.String "echoed"]) in
          let original = J.member "items" (inspect ()) in
          let samples = ref [] in
          for generation = 1 to rounds do
            overlays generation;
            if generation <= 5 then inspect_identity generation;
            let client = connect ~root ~build in
            ignore (tool client "graded_context" (J.Object ["theory", J.String "LifecycleView"]));
            let previous = Atomic.get entered in
            ignore (tool client "graded_manage" (J.Object ["action", J.String "submit";
                "tool", J.String "graded_context";
                "arguments", J.Object ["theory", J.String "LifecycleView"]]));
            let deadline = patient_deadline () in
            while Atomic.get entered = previous && not (Deadline.expired deadline) do Unix.sleepf 0.001 done;
            if Atomic.get entered <> previous + 1 then failwith "the background attempt did not inherit job state";
            disconnect client;
            check "each disconnected service session retires exactly once"
              (Atomic.get finished = generation);
            Research_service.set_documents service [];
            if generation mod 5 = 0 then (
              if generation > 5 then inspect_identity generation;
              let receipt = tool monitor "graded_manage" (J.Object ["action", J.String "collect"]) in
              samples := J.as_integer (J.member "liveBytesAtLastGC" receipt) :: !samples;
              check "the independent active context survives collection and overlay churn"
                (J.member "items" (inspect ()) = original && Weak.check sources 0 && Weak.check sources 1);
              Gc.full_major (); Gc.full_major ();
              for index = 2 to 2 * generation + 1 do
                if generation = 5 && index = 2 * generation then
                  check "the live reused signature owns exactly its latest canonical metadata source" (Weak.check sources index)
                else check (Printf.sprintf "retired checked-source %d from generation %d has no remaining strong roots at checkpoint %d"
                         (index mod 2) (index / 2) generation) (not (Weak.check sources index))
              done)
          done;
          let samples = List.rev !samples in
          let baseline = List.hd samples in
          check "post-warmup live data stays within a bounded lifecycle allowance"
            (List.for_all (fun bytes -> bytes <= baseline + 2 * 1024 * 1024) samples);
          measure "lifecycle: %d rounds, active jobs cancelled, post-GC live bytes %s"
            rounds (String.concat "," (List.map string_of_int samples));
          disconnect monitor;
          pinned := None;
          ignore (Theory_loader.trim_caches authority);
          Gc.full_major (); Gc.full_major ();
          for index = 0 to Weak.length sources - 1 do
            check "ending the final active context releases its source generation" (not (Weak.check sources index))
          done;
          check "all service sessions finished after the bounded soak"
            (Atomic.get created = Atomic.get finished && Research_service.empty service)));
  run "six live namespaces release replaced contexts and terminal jobs without resetting GC roots" (fun () ->
      Runtime_memory.configure ~mebibytes:0;
      let root = temporary_directory "graded-six-live-" and build = "six-live" in
      let base = Foundation.create (Bootstrap.create ()) in
      let authority = Theory_loader.authority base in
      let count = 6 and rounds = 12 in
      let service = Research_service.create ~jobs:2 ~capacity:6 ~authority ~build ~workspace:(Graded_editor.Workspace.create root) base in
      let sources = Weak.create (count * (rounds + 1)) in
      let names = Array.init count (fun i -> "Continuous" ^ string_of_int i) in
      let entered = Array.init count (fun _ -> Atomic.make 0) and generation = Atomic.make 0 in
      let created = Atomic.make 0 and finished = Atomic.make 0 in
      let overlays version =
        (* Distinct declaration bodies with constant-size syntax: changing
           the four literal positions forces fresh nominal generations without
           growing the retained live input throughout this bounded run. *)
        let body = String.concat " ∧ " (List.init 4 (fun bit ->
            if version land (1 lsl bit) = 0 then "⊤" else "⊥")) in
        let engine = ref (Document_engine.create base) in
        Array.iteri (fun index name ->
            let source = Source.make ~uri:(Graded_editor.Workspace.uri_of_path (Filename.concat root (name ^ ".grd")))
                ~version ("theory " ^ name ^ " where\ndef witness : prop where witness = " ^ body
                          ^ "\n/// " ^ String.make 32768 'c' ^ "\nlemma identity: shows ⊤ = ⊤ by refl\n") in
            Weak.set sources (version * count + index) (Some source);
            engine := Document_engine.update !engine ~name:(Theory_name.of_string name) source) names;
        Research_service.set_documents service (Document_engine.documents !engine) in
      let wrap name call arguments =
        let result = call arguments in
        if name = "graded_context" && Option.is_some (Domain.DLS.get Research_environment.running_job) then (
          let theory = J.member "theory" arguments in
          let index = Array.to_list names |> List.find_index (fun name -> theory = J.String name) |> Option.get in
          Atomic.incr entered.(index);
          if Atomic.get generation mod 4 = 0 then raise Out_of_memory;
          while not ((Domain.DLS.get Research_environment.cancellation) ()) do Unix.sleepf 0.001 done;
          raise Search_control.Cancelled);
        result in
      let factory _peer =
        let index = Atomic.fetch_and_add created 1 in
        let session = Research_service.tools ~wrap service in
        {session with finish = (fun () -> session.finish (); Atomic.incr finished;
             if index mod 3 = 2 then raise Out_of_memory)} in
      let server = Research_socket.listen ~root ~build ~unsaved:Fun.id factory in
      let clients = ref [] in
      let anchors = Array.make count J.Null and current = Array.make count J.Null and jobs = Array.make count J.Null in
      let parallel action =
        let workers = List.init count (fun index -> Domain_budget.spawn (fun () ->
            try action index; Ok () with error -> Error error)) in
        let error = ref None in
        List.iter (fun worker -> match Domain.join worker with
            | Ok () -> () | Error failure -> if !error = None then error := Some failure) workers;
        Option.iter raise !error in
      let release client handles = ignore (tool client "graded_manage"
          (J.Object ["action", J.String "release"; "handles", J.Array handles])) in
      Fun.protect ~finally:(fun () ->
          List.iter disconnect !clients;
          Research_socket.close server;
          Research_service.close service) (fun () ->
          overlays 0;
          for _ = 1 to count do clients := !clients @ [connect ~root ~build] done;
          let client index = List.nth !clients index in
          parallel (fun index ->
              let receipt = tool (client index) "graded_context" (J.Object ["theory", J.String names.(index)]) in
              anchors.(index) <- J.member "context" receipt;
              current.(index) <- anchors.(index));
          let samples = ref [] in
          for version = 1 to rounds do
            Atomic.set generation version;
            overlays version;
            parallel (fun index ->
                let client = client index in
                let next = tool client "graded_context" (J.Object ["theory", J.String names.(index)]) in
                let previous = Atomic.get entered.(index) in
                let job = tool client "graded_manage" (J.Object ["action", J.String "submit";
                    "tool", J.String "graded_context"; "arguments", J.Object ["theory", J.String names.(index)]]) in
                let job = J.member "job" job and deadline = patient_deadline () in
                while Atomic.get entered.(index) = previous do
                  if Deadline.expired deadline then failwith "a six-namespace background context never entered";
                  Unix.sleepf 0.001
                done;
                ignore (tool client "graded_manage" (J.Object ["action", J.String "cancel"; "handle", job]));
                let terminal = tool client "graded_manage" (J.Object ["action", J.String "poll";
                    "handle", job; "waitSeconds", J.integer 5]) in
                check "cancelled or exhausted real jobs reach a terminal result"
                  (J.member "status" terminal <> J.String "running");
                let old = (if current.(index) = anchors.(index) then [] else [current.(index)])
                    @ (if jobs.(index) = J.Null then [] else [jobs.(index)]) in
                if old <> [] then release client old;
                current.(index) <- J.member "context" next;
                jobs.(index) <- job);
            let status = tool (client 0) "graded_status" (J.Object []) in
            check "six active namespaces keep only their pinned, current and latest terminal handles"
              (J.member "connections" status = J.integer count && J.member "workspaceObjects" status = J.integer (3 * count)
               && J.member "pendingHandleAttempts" status = J.integer 0
               && J.member "activeOperations" status = J.integer 0 && J.member "queuedOperations" status = J.integer 0
               && J.member "workspaceAbandonedOperations" status = J.integer 0
               && J.member "available" status = J.Bool true
               && J.member "pressure" (J.member "load" status) = J.String "low");
            if version mod 3 = 0 then (
              Gc.full_major (); Gc.full_major ();
              let live = (Runtime_memory.usage ()).live_bytes in
              samples := live :: !samples;
              for old = 1 to version - 1 do
                for index = 0 to count - 1 do
                  check "ordinary activity retains no replaced semantic source generation"
                    (not (Weak.check sources (old * count + index)))
                done
              done)
          done;
          parallel (fun index ->
              let facts = tool (client index) "graded_inspect" (J.Object ["view", J.String "facts";
                  "handle", anchors.(index); "query", J.String "witness"]) in
              check "an unused proof handle remains valid until explicit release"
                (J.member "items" facts <> J.Array []);
              release (client index) [anchors.(index); current.(index); jobs.(index)]);
          Gc.full_major (); Gc.full_major ();
          for index = 0 to count - 1 do
            check "explicit release clears formerly unused pinned generations" (not (Weak.check sources index))
          done;
          Research_service.set_documents service [];
          ignore (tool (client 0) "graded_manage" (J.Object ["action", J.String "collect"]));
          Gc.full_major (); Gc.full_major ();
          for index = 0 to Weak.length sources - 1 do
            check "live empty namespaces retain no retired source snapshots" (not (Weak.check sources index))
          done;
          let status = tool (client 0) "graded_status" (J.Object []) in
          check "six still-connected empty namespaces retain no job or operation ownership"
            (J.member "connections" status = J.integer count && J.member "workspaceObjects" status = J.integer 0
             && J.member "retainedSourceBytes" status = J.integer 0
             && J.member "pendingHandleAttempts" status = J.integer 0 && J.member "activeOperations" status = J.integer 0);
          let samples = List.rev !samples in
          let baseline = List.hd samples in
          check "six-namespace post-warmup reachable memory has a bounded plateau"
            (List.for_all (fun bytes -> bytes <= baseline + 4 * 1024 * 1024) samples);
          measure "six namespaces: %d rounds, %d cancellations/faults, post-GC live bytes %s"
            rounds (rounds * count) (String.concat "," (List.map string_of_int samples)));
      check "all six namespaces retire despite finish faults" (Atomic.get created = count && Atomic.get finished = count)));
  finish ()
