(** A stdio LSP transport. One background domain checks immutable document
    jobs, and another the closed theories a client asked for, started while no
    open document waits; the main domain continues receiving edits and
    discards stale completions. Requests that replay proofs, such as hovers
    and proof states, are answered on a further domain, one at a time. These
    domains are permanent, from a pool ({!workers}). *)
open Graded
open Graded_editor
open Graded_research
open Graded_wire

(* How long the language server's shutdown awaits each cancelled check or
   replay together, before leaving it to end on its own. VS Code's language
   client kills a server that has not exited 2 s after it was told to, so the
   server leaves itself time within that to close its research service and
   write the theory images it has queued. *)
let shutdown_seconds = 1.

type running = {
  job : Lsp_session.job;
  cancelled : bool Atomic.t;
  superseded : bool Atomic.t;
  (** The document has changed since: the check stops once its imports have
      loaded, unless it is [cancelled] before. *)
  result : Lsp_session.outcome option Atomic.t;
  progress : Theory_document.progress option Atomic.t;  (** The latest report not yet sent. *)
  imports : Lsp_session.loading option Atomic.t;  (** The latest tally of its imports not yet sent. *)
  worker : Research_pool.worker;
}

(* A request that replays proofs, answered on a domain of its own over the
   session as it stood when it arrived, so that the loop goes on receiving
   edits meanwhile; such requests are answered one at a time, in order. *)
type query = {
  id : Json.t;
  stopped : bool Atomic.t;  (** The client cancelled the request. *)
  answer : (cancelled:(unit -> bool) -> Json.t list);
}

type answering = { query : query; messages : Json.t list option Atomic.t; replayer : Research_pool.worker }

(* A survey of what the shared cache retains, read on a worker from a
   snapshot of the session ({!Lsp_session.survey}): it reads every retained
   theory and its imports, which took 5 to 8 s on the request loop while
   four domains checked on a loaded host, and the cache publishes as often
   as every theory a check loads. *)
type surveying = { survey : (Lsp_session.survey, exn) result option Atomic.t; surveyor : Research_pool.worker }

(* A check of closed theories, beside which open documents are checked. *)
type background = {
  stop : bool Atomic.t;
  ended : Lsp_session.background_outcome option Atomic.t;
  checker : Research_pool.worker;
}

(* The permanent domains that run checks, replays and surveys: one each for
   open documents, closed theories, replays and surveys. A domain that
   ends stops every domain while it hands its heap over, which took 11 s
   after a large check on a loaded host, and a new one stops them all to
   set its minor heap; the loop joined each check's domain as it finished,
   and stood still meanwhile. The pool's domains, which run work as work
   of the process ({!Runtime_memory.working}), are never ended or joined:
   the process exits with them waiting for work. Work given to a worker
   has only to wake the loop and return once it has published its result,
   so the loop awaits the worker then. *)
let workers = 4

(* While a check runs, the main loop wakes this often to send its progress;
   reports of what the shared cache has published are sent at most this
   often too. *)
let progress_interval = 0.1

(* How long edits must pause before an edited document is checked again. *)
let debounce = 0.3

(* Whether a message read is the editor's heartbeat request. *)
let heartbeat = function
  | Ok message -> (try Json.member_opt "method" message = Some (Json.String "graded/ping") with Json.Schema _ -> false)
  | Error _ -> false

(* A turn of the loop that kept a message waiting this long is reported on
   standard error, with what held the loop. *)
let watch_threshold = 5.

(* Both message directions are bounded, as the framing and the JSON codec
   require. *)
let limit = Limits.editor.max_bytes


(* A message that cannot be encoded (too large, too deep, or invalid text) is
   not sent. A response becomes that request's error; any other message is
   replaced by a log saying what could not be sent. *)
let encoded message =
  match Limits.encode Limits.editor message with
  | body -> body
  | exception Json.Unencodable reason ->
      let field name = try Json.member_opt name message with Json.Schema _ -> None in
      let replacement = match field "id", field "method" with
        | Some id, None -> Lsp_json.error id Lsp_json.Internal_error (Lsp_json.sentence ("the reply could not be encoded: " ^ reason))
        | _, method_ ->
            let what = match method_ with Some (String name) -> name | _ -> "a message" in
            Lsp_json.log Lsp_json.Error (Lsp_json.sentence (Printf.sprintf "the server could not send %s: %s" what reason)) in
      Json.encode replacement

(* Executable and store metadata is attached only to the successful
   initialisation reply. The session also serves in-process clients. *)
let identify_server ~build ~proof_cache =
  let cache = match proof_cache with
    | None -> ["proofCache", Json.Null]
    | Some root when Text.invalid_offset root = None -> ["proofCache", Json.String root]
    | Some _ -> [] in
  let runtime = Json.Object (("frontendIdentity", Json.String Frontend_identity.digest) :: cache) in
  let put field value members = (field, value) :: List.remove_assoc field members in
  let update field change fields =
    List.map (function
        | name, Json.Object members when String.equal name field -> name, Json.Object (change members)
        | member -> member) fields in
  function
  | Json.Object fields ->
      Json.Object (update "result" (fun result ->
          result
          |> update "serverInfo" (put "version" (Json.String build))
          |> update "capabilities" (update "experimental" (put "gradedRuntime" runtime))) fields)
  | other -> other

(* What the main loop owns between its turns. Each stage of a turn is a
   function of this record, so that none holds the others' state in
   captured references. *)
type loop = {
  options : Runtime_options.t;
  workspace : Workspace.t;
  backend : unit -> Theory_document.backend;
  authority : Theory_loader.authority;
  research : Research_service.t;
  send : Json.t -> unit;
  (* The checking domain writes one byte here when it finishes, so the main
     loop sleeps until either input or a result arrives. *)
  wake_write : Unix.file_descr;
  pool : Research_pool.t;
  mutable session : Lsp_session.t;
  mutable running : running option;
  mutable background : background option;
  queries : query Queue.t;
  mutable answering : answering option;
  mutable surveying : surveying option;
  mutable settled : float;  (** No edit has arrived for [debounce] seconds after this time. *)
  mutable followed : int;
  mutable refreshed : float;
  mutable heard : float;  (** When the editor last sent a message. *)
  mutable maintained : float;  (** When the authority's memory was last looked after. *)
  watch : Loop_watch.t;
}

let install loop (state, messages) =
  loop.session <- state;
  Research_service.set_documents loop.research (Lsp_session.documents state);
  List.iter loop.send messages

(* A check waiting for research to release the shared authority observes its
   cancellation once woken. *)
let cancel loop worker = Atomic.set worker.cancelled true; Theory_loader.wake loop.authority

let quiet loop = Unix.gettimeofday () >= loop.settled

(* A check no longer current gives up its document's own commands at once,
   and its imports too unless they are still wanted, which is judged once
   edits pause, so that typing parses no import header: what the check
   loads is then what the next check of the document would load. *)
let supersede loop worker =
  if not (Atomic.exchange worker.superseded true) then Theory_loader.wake loop.authority;
  if quiet loop && not (Atomic.get worker.cancelled) then
    match Lsp_session.relevance loop.session worker.job with
    | Lsp_session.Irrelevant -> cancel loop worker
    | Relevant | Imports_relevant -> ()

(* Reports a finished survey of what the shared cache retains, and starts
   another once the cache has published since the last began, at most every
   [progress_interval]. *)
let follow loop =
  Option.iter (fun surveying -> match Atomic.get surveying.survey with
      | None -> ()
      | Some outcome ->
          Research_pool.await surveying.surveyor;
          loop.surveying <- None;
          match outcome with
          | Ok survey ->
              let state, messages = Lsp_session.adopt loop.session survey in
              loop.session <- state; List.iter loop.send messages
          | Error error ->
              Stderr_line.print ("graded_lsp: reading what the shared cache retains failed: " ^ Printexc.to_string error))
    loop.surveying;
  let revision = Theory_loader.revision loop.authority in
  let now = Unix.gettimeofday () in
  if Option.is_none loop.surveying && revision <> loop.followed && now -. loop.refreshed >= progress_interval then (
    loop.followed <- revision; loop.refreshed <- now;
    let basis = loop.session and survey = Atomic.make None in
    (* Whatever ends the survey reaches the loop, which reports it. *)
    let read () =
      let outcome = match Lsp_session.survey basis with
        | surveyed -> Ok surveyed
        | exception error -> Error error in
      Atomic.set survey (Some outcome);
      ignore (Unix.write_substring loop.wake_write "s" 0 1) in
    match let surveyor = Research_pool.take loop.pool in Research_pool.give surveyor read; surveyor with
    | surveyor -> loop.surveying <- Some {survey; surveyor}
    | exception error when Control_exception.confined error ->
        Stderr_line.print ("graded_lsp: reading what the shared cache retains could not start: " ^ Printexc.to_string error))

let stop loop checker = Atomic.set checker.stop true; Theory_loader.wake loop.authority

(* Forwards what the running document check reports and collects its outcome. *)
let advance_check loop =
  Option.iter (fun worker ->
      if not (Lsp_session.current loop.session worker.job) then supersede loop worker;
      (* A check out of view gives way to the document in view. *)
      if not (Atomic.get worker.cancelled) && Lsp_session.preempted loop.session worker.job then cancel loop worker;
      Lsp_session.attend loop.session worker.job;
      Option.iter (fun tally ->
          let state, messages = Lsp_session.importing loop.session worker.job tally in
          loop.session <- state; List.iter loop.send messages) (Atomic.exchange worker.imports None);
      Option.iter (fun report -> List.iter loop.send (Lsp_session.progress loop.session worker.job report))
        (Atomic.exchange worker.progress None);
      match Atomic.get worker.result with
      | Some outcome ->
          Research_pool.await worker.worker;
          loop.running <- None;
          install loop (Lsp_session.finish loop.session outcome)
      | None -> ()) loop.running

let advance_background loop =
  Option.iter (fun checker ->
      if not (Lsp_session.background_current loop.session) then stop loop checker;
      match Atomic.get checker.ended with
      | Some outcome ->
          Research_pool.await checker.checker;
          loop.background <- None;
          install loop (Lsp_session.finish_background loop.session outcome)
      | None -> ()) loop.background

(* Sends the replies of a finished replay, then starts the next waiting request. *)
let advance_replay loop =
  (match loop.answering with
   | Some current when Option.is_some (Atomic.get current.messages) ->
       Research_pool.await current.replayer;
       loop.answering <- None;
       List.iter loop.send (Option.get (Atomic.get current.messages))
   | Some _ | None -> ());
  (* A request cancelled while it waited is answered so without replaying it. *)
  while Option.is_none loop.answering && not (Queue.is_empty loop.queries) && Atomic.get (Queue.peek loop.queries).stopped do
    loop.send (Lsp_session.cancelled (Queue.pop loop.queries).id)
  done;
  if Option.is_none loop.answering && not (Queue.is_empty loop.queries) then (
    let query = Queue.pop loop.queries in
    let messages = Atomic.make None in
    (* The session answers every failure it can confine; any other
       reaches the loop when it awaits the worker. *)
    let replay () = Fun.protect ~finally:(fun () ->
        ignore (Atomic.compare_and_set messages None (Some []));
        ignore (Unix.write_substring loop.wake_write "q" 0 1))
        (fun () -> Atomic.set messages (Some (query.answer ~cancelled:(fun () -> Atomic.get query.stopped)))) in
    match let replayer = Research_pool.take loop.pool in Research_pool.give replayer replay; replayer with
    | replayer -> loop.answering <- Some {query; messages; replayer}
    | exception error when Control_exception.confined error ->
        loop.send (Lsp_json.error query.id Lsp_json.Internal_error (Lsp_json.sentence ("The request could not start: " ^ Printexc.to_string error))))

(* An edited document is checked again once edits pause. *)
let start_check loop =
  if Option.is_none loop.running && quiet loop then (
    let state, job, messages = Lsp_session.next loop.session in
    install loop (state, messages);
    Option.iter (fun job ->
        let cancelled = Atomic.make false and superseded = Atomic.make false and imported = Atomic.make false
        and result = Atomic.make None and progress = Atomic.make None and imports = Atomic.make None in
        (* Whatever ends the check, it ends with an outcome and wakes
           the loop, so that the document is never left checking. *)
        let check () =
          let cancelled () = Atomic.get cancelled || (Atomic.get superseded && Atomic.get imported) in
          let control = Search_control.start {Search_control.default with cancelled} in
          let outcome = try
              Lsp_session.run ~jobs:loop.options.jobs ~control ~backend:(loop.backend ())
                ~on_progress:(fun report -> Atomic.set progress (Some report))
                ~on_imports:(fun tally -> Atomic.set imports (Some tally))
                ~on_imported:(fun () -> Atomic.set imported true) job ~read:(Workspace.read loop.workspace)
            with error when error != Sys.Break -> Lsp_session.failed_check job error in
          Atomic.set result (Some outcome);
          ignore (Unix.write_substring loop.wake_write "x" 0 1) in
        match let worker = Research_pool.take loop.pool in Research_pool.give worker check; worker with
        | worker -> loop.running <- Some {job; cancelled; superseded; result; progress; imports; worker}
        | exception error when Control_exception.confined error ->
            install loop (Lsp_session.finish loop.session (Lsp_session.failed_check job error))) job)

(* A check of closed theories goes on beside the open documents' checks. *)
let start_background loop =
  if Option.is_none loop.running && Option.is_none loop.background then (
    let state, check, messages = Lsp_session.next_background loop.session in
    install loop (state, messages);
    Option.iter (fun check ->
        let stop = Atomic.make false and ended = Atomic.make None in
        let run () =
          let control = Search_control.start {Search_control.default with cancelled = (fun () -> Atomic.get stop)} in
          let outcome = try
              Lsp_session.run_background ~jobs:loop.options.jobs ~control ~backend:(loop.backend ())
                check ~read:(Workspace.read loop.workspace)
            with error when error != Sys.Break -> Lsp_session.failed_background check error in
          Atomic.set ended (Some outcome);
          ignore (Unix.write_substring loop.wake_write "b" 0 1) in
        match let checker = Research_pool.take loop.pool in Research_pool.give checker run; checker with
        | checker -> loop.background <- Some {stop; ended; checker}
        | exception error when Control_exception.confined error ->
            install loop (Lsp_session.finish_background loop.session (Lsp_session.failed_background check error))) check)

(* Every running check and replay is told to stop at once, and then all are
   awaited together for at most [shutdown_seconds]: awaiting each in turn,
   each told only when its turn came, gave each its own wait, and the exit
   outlasted the editor's patience. A domain that has not ended by then is
   left to end on its own, reported, rather than holding the exit of the
   process for as long as its work ignores the cancellation. *)
let reap loop =
  let shutdown = Deadline.after shutdown_seconds in
  let domains = List.concat [
      Option.fold ~none:[] ~some:(fun answering ->
          Atomic.set answering.query.stopped true;
          ["a request's replay", (fun () -> Option.is_some (Atomic.get answering.messages)), answering.replayer]) loop.answering;
      Option.fold ~none:[] ~some:(fun worker ->
          cancel loop worker;
          ["a document check", (fun () -> Option.is_some (Atomic.get worker.result)), worker.worker]) loop.running;
      Option.fold ~none:[] ~some:(fun checker ->
          stop loop checker;
          ["a background check", (fun () -> Option.is_some (Atomic.get checker.ended)), checker.checker]) loop.background] in
  while not (List.for_all (fun (_, ended, _) -> ended ()) domains) && not (Deadline.expired shutdown) do Unix.sleepf 0.005 done;
  List.iter (fun (what, ended, worker) ->
      if ended () then Research_pool.await worker
      else Stderr_line.print (Printf.sprintf "graded_lsp: %s did not stop within %g s of the shutdown and is left to end on its own" what shutdown_seconds))
    domains;
  loop.answering <- None;
  loop.running <- None;
  loop.background <- None

(* How long the loop may sleep before something it must do: report a running
   check's progress, follow the shared cache once its report is due, check an
   edited document once edits have paused, or try again for the research
   socket. [None] means until input arrives. *)
let wait_seconds loop ~checking ~claiming =
  let now = Unix.gettimeofday () in
  let waits = (if checking then [progress_interval] else [])
    @ (if Theory_loader.revision loop.authority <> loop.followed then [progress_interval -. (now -. loop.refreshed)] else [])
    @ (if Option.is_none loop.running && not (quiet loop) then [loop.settled -. now] else [])
    @ Option.to_list claiming
    @ [loop.maintained +. Research_service.maintenance_interval -. now] in
  match waits with [] -> -1. | first :: rest -> Float.max 0.001 (List.fold_left Float.min first rest)

let serve (options : Runtime_options.t) =
  (* The editor's server keeps what it checks for as long as the editor
     runs, and agents attached to it add theirs, so it protects the host as
     a batch check does, with a budget unless one was asked for. *)
  Runtime_options.protect_host ();
  let setup = Runtime_options.setup options in
  let {Runtime_options.workspace; base; backend; theory_images; admit; libraries; _} = setup in
  (* Only this process writes the protocol stream; children, such as the
     OCaml compiler and extension workers, inherit stderr as their stdout. *)
  let protocol = Unix.dup ~cloexec:true Unix.stdout |> Unix.out_channel_of_descr in
  Unix.dup2 Unix.stderr Unix.stdout;
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
  let send message =
    let body = encoded message in
    output_string protocol (Framing.header body);
    output_string protocol body;
    flush protocol in
  let authority = Theory_loader.authority ~source_exists:(Workspace.readable workspace) ?verifier:(Runtime_options.verifier setup) ?recorded:(Runtime_options.recorded setup) ?admit base in
  (* Research shares the editor's warm cache and job count: a theory the
     editor has checked loads into a research context without rechecking. *)
  let build = Graded_build.Build_identity.digest in
  let proof_cache = Option.map (fun _ -> options.artefact_cache) theory_images in
  let identify = identify_server ~build ~proof_cache in
  let research = Research_service.create ~jobs:options.jobs ?grace:options.research_grace ~authority ?theory_images
      ~backend:(backend ()) ?libraries ~build ~workspace base in
  (* A restarted editor's previous server may still be exiting, and a server
     for the same folder in another window keeps the root while it runs.
     Meanwhile this one checks and edits, and takes over agents' attachment
     as soon as the root is released. *)
  let research_claim = Research_socket.claim ~root:options.root ~build ~marker:(Research_service.handle_marker research)
      ~report:(fun message -> Stderr_line.print ("graded_lsp: " ^ message))
      ~buffers:(Research_service.buffers research) ~unsaved:(Research_service.unsaved research)
      (fun peer -> Research_service.tools ~peer research) in
  (* Whether or not it holds the editor endpoint, the server tells the
     research of every process for the root which of its buffers are
     unsaved, so that none applies an edit over them. *)
  let window = match Research_buffers.open_window ~root:options.root ~buffers:(Research_service.buffers research)
                 ~unsaved:(Research_service.unsaved research) () with
    | window -> Some window
    | exception (Unix.Unix_error _ | Graded.Refusal.Refused _ as error) ->
        Stderr_line.print ("graded_lsp: research in other processes cannot see this editor's unsaved buffers: "
                           ^ Printexc.to_string error);
        None in
  (* A rename asks which theories could name what it renames. The imports are
     read from the files, and those of unchanged files kept from one to the next. *)
  let imports = Research_dependants.create () in
  let dependants ~poll theory =
    let index = Research_dependants.index ~poll imports ~roots:(Research_dependants.workspace_roots workspace) in
    Research_dependants.closure index [theory] @ Research_dependants.linkers index [theory] in
  let wake_read, wake_write = Unix.pipe ~cloexec:true () in
  let loop = {options; workspace; backend; authority; research; send; wake_write; pool = Research_pool.create ~size:workers;
              session = Lsp_session.create ~authority ~read:(Workspace.read workspace) ~dependants ~name_of_uri:(Workspace.name_of_uri workspace) base;
              running = None; background = None; queries = Queue.create (); answering = None; surveying = None;
              settled = 0.; followed = -1; refreshed = neg_infinity;
              heard = Unix.gettimeofday (); maintained = Unix.gettimeofday ();
              watch = Loop_watch.create ~threshold:watch_threshold ~report:(fun text -> Stderr_line.print ("graded_lsp: " ^ text)) ()} in
  Runtime_memory.serve_responsively ();
  Runtime_memory.on_long_pause (fun pause -> Stderr_line.print ("graded_lsp: " ^ Runtime_memory.describe_pause pause));
  (* While no check of its own runs, the loop also wakes when a theory is
     published into the shared authority, as research does, so that
     graded/theories reports it at once. At most one such byte is pending. *)
  let idle = Atomic.make true and woken = Atomic.make false in
  Theory_loader.on_publish authority (fun () ->
      if Atomic.get idle && Atomic.compare_and_set woken false true then
        ignore (Unix.write_substring wake_write "p" 0 1));
  Research_service.attach_editor research;
  (* The root is released first, so that a successor can serve agents while
     this server's own checks, research and attached sessions wind down. *)
  let release_root () =
    try Research_socket.abandon research_claim with error when not (Control_exception.is_control error) ->
      Stderr_line.print ("graded_lsp: releasing the research socket failed: " ^ Printexc.to_string error) in
  (* Each step of the exit is timed, and an exit that takes a second or
     more says which steps took it: the editor gives a server 2 s. *)
  let wind_down () =
    let steps = ref [] in
    let step name action =
      let started = Unix.gettimeofday () in
      Fun.protect action ~finally:(fun () -> steps := (name, Unix.gettimeofday () -. started) :: !steps) in
    Fun.protect (fun () ->
        step "releasing the research socket" release_root;
        step "stopping checks and replays" (fun () -> reap loop);
        step "closing the research service" (fun () -> Research_service.close research);
        step "closing the research socket" (fun () -> Option.iter Research_socket.close (Research_socket.claimed research_claim));
        step "closing the buffer window" (fun () -> Option.iter Research_buffers.close_window window))
      ~finally:(fun () ->
          let total = List.fold_left (fun total (_, seconds) -> total +. seconds) 0. !steps in
          if total >= 1. then
            Stderr_line.print (Printf.sprintf "graded_lsp: the exit took %.1f s: %s" total
                                 (String.concat ", " (List.rev_map (fun (name, seconds) -> Printf.sprintf "%s %.1f s" name seconds) !steps)));
          close_out_noerr protocol; Unix.close wake_read; Unix.close wake_write) in
  Fun.protect ~finally:wind_down (fun () ->
      let inbox = Queue.create () in
      (* An oversized frame's header still marks the next frame's boundary,
         so the frame is skipped and the connection continues. *)
      let oversized size =
        Queue.push (Error (Lsp_json.Invalid_request, Printf.sprintf "a message of %d bytes exceeds the %d-byte limit and was ignored" size limit)) inbox in
      let decoder = Limits.decoder ~on_oversized:oversized Limits.editor in
      let buffer = Bytes.create 32768 in
      let eof = ref false and failed = ref false in
      let read_input timeout =
        let ready, _, _ = try Unix.select [Unix.stdin; wake_read] [] [] timeout
          with Unix.Unix_error (Unix.EINTR, _, _) -> [], [], [] in
        (* A signal may interrupt a read after the descriptor was found
           ready; the next wait finds it ready again. *)
        let read fd = try Some (Unix.read fd buffer 0 (Bytes.length buffer))
          with Unix.Unix_error (Unix.EINTR, _, _) -> None in
        if List.mem wake_read ready then (
          Atomic.set woken false;
          ignore (read wake_read));
        match if List.mem Unix.stdin ready && not !failed then read Unix.stdin else None with
        | None -> ()
        | Some count -> (
          let frames () =
            if count = 0 then (Framing.finish decoder; eof := true; [])
            else Framing.feed decoder (Bytes.sub_string buffer 0 count) in
          match frames () with
          | exception Framing.Error message ->
              (* A malformed header leaves no trustworthy message boundary, so
                 the connection cannot continue. Say why before exiting. *)
              let reason = Printf.sprintf "a malformed message frame was received (%s), so the server is exiting" message in
              Stderr_line.print ("graded_lsp: " ^ reason);
              (try send (Lsp_json.log Lsp_json.Error (Lsp_json.sentence reason)) with Sys_error _ -> ());
              failed := true
          | bodies -> List.iter (fun body ->
              Queue.push (try Ok (Limits.parse Limits.editor body) with Json.Error error -> Error (Lsp_json.Parse_error, error.message)) inbox)
              bodies) in
      let cancelled id =
        if not !eof then read_input 0.;
        Queue.fold (fun found message -> found || match message with
          | Ok message ->
              (try Json.member "method" message = Json.String "$/cancelRequest"
                   && Json.member "id" (Json.member "params" message) = id
               with Json.Schema _ -> false)
          | Error _ -> false) false inbox in
      let stage name action = Loop_watch.stage loop.watch name action in
      while not !eof && not !failed && Lsp_session.exit_code loop.session = None do
        stage "forwarding a check's reports" (fun () -> advance_check loop);
        stage "forwarding the closed theories' check" (fun () -> advance_background loop);
        stage "sending a replay's answers" (fun () -> advance_replay loop);
        (* What the checks, and other users of the shared cache, have
           published so far. *)
        stage "following the shared cache" (fun () -> follow loop);
        stage "starting a check" (fun () -> start_check loop);
        stage "starting the closed theories' check" (fun () -> start_background loop);
        let checking = Option.is_some loop.running || Option.is_some loop.background in
        Atomic.set idle (not checking);
        (* Sleep until input arrives or a running check finishes. Until it
           holds the research socket, the loop also wakes to try again for it. *)
        let claiming = stage "claiming the research socket" (fun () -> Research_socket.pursue research_claim) in
        if Queue.is_empty inbox && not !eof
           && Option.fold ~none:true ~some:(fun worker -> Option.is_none (Atomic.get worker.result)) loop.running
           && Option.fold ~none:true ~some:(fun checker -> Option.is_none (Atomic.get checker.ended)) loop.background
           && Option.fold ~none:(Queue.is_empty loop.queries)
                ~some:(fun current -> Option.is_none (Atomic.get current.messages)) loop.answering
           && Option.fold ~none:true ~some:(fun surveying -> Option.is_none (Atomic.get surveying.survey)) loop.surveying
        then Loop_watch.wait loop.watch (fun () ->
            (* Whether input arrived during the turn, and so waited for it. *)
            let waiting = match Unix.select [Unix.stdin] [] [] 0. with
              | ready, _, _ -> ready <> []
              | exception Unix.Unix_error (Unix.EINTR, _, _) -> false in
            read_input (wait_seconds loop ~checking ~claiming);
            waiting);
        (* The editor's heartbeat asks whether the server answers, and is no
           sign that anyone is working: it neither delays maintenance nor
           counts as work that a collection would hold up. *)
        if Queue.fold (fun heard message -> heard || not (heartbeat message)) false inbox then
          loop.heard <- Unix.gettimeofday ();
        let now = Unix.gettimeofday () in
        if now -. loop.maintained >= Research_service.maintenance_interval then (
          stage "looking after memory" (fun () ->
              Research_service.maintain research ~busy:(checking || loop.heard >= loop.maintained)
                ~swap_used_bytes:(Graded_host.Process_memory.swap_used_bytes ()));
          loop.maintained <- now);
        (* A request may poll for its cancellation, reading further input into
           the inbox; those messages are then handled in order. *)
        while not (Queue.is_empty inbox) && Lsp_session.exit_code loop.session = None do
          match Queue.pop inbox with
          | Error (code, message) ->
              (* The message may have been an edit, which the open
                 documents no longer reflect. *)
              let text = Lsp_json.sentence message in
              send (Lsp_json.error Json.Null code text);
              send (Lsp_json.log Lsp_json.Error text);
              install loop (Lsp_session.dropped loop.session message)
          | Ok message ->
              let method_ = try Json.member_opt "method" message with Json.Schema _ -> None in
              if method_ = Some (Json.String "textDocument/didChange") then
                loop.settled <- Unix.gettimeofday () +. debounce;
              (* A cancellation reaches a request answered or waiting
                 on the replaying domain too. *)
              (try
                 if method_ = Some (Json.String "$/cancelRequest") then (
                   let target = Json.member "id" (Json.member "params" message) in
                   Option.iter (fun current -> if current.query.id = target then Atomic.set current.query.stopped true) loop.answering;
                   Queue.iter (fun query -> if query.id = target then Atomic.set query.stopped true) loop.queries)
               with Json.Schema _ -> ());
              let name = match method_ with Some (Json.String name) -> name | _ -> "a message" in
              let work action = if heartbeat (Ok message) then action () else Runtime_memory.working action in
              Loop_watch.stage loop.watch ~input:true ("answering " ^ name) (fun () -> work (fun () ->
                  match Lsp_session.deferred loop.session message with
                  | Some (state, answer) ->
                      install loop (state, []);
                      Queue.push {id = Json.member "id" message; stopped = Atomic.make false; answer} loop.queries
                  | None ->
                      let state, replies = Lsp_session.receive ~cancelled loop.session message in
                      let replies = if method_ = Some (Json.String "initialize") then List.map identify replies else replies in
                      install loop (state, replies)))
        done
      done;
      if !failed then 1 else
      match Lsp_session.exit_code loop.session with Some code -> code | None -> if Lsp_session.stopping loop.session then 0 else 1)

let () =
  let usage = "graded_lsp [--root DIRECTORY] [--library-path DIRECTORY] [--jobs N] [--ml-sdk DIRECTORY] [--ocamlc PROGRAM] [--ml-timeout SECONDS]\
               \ [--research-grace SECONDS]" in
  Runtime_options.main ~program:"graded_lsp" ~workload:Checking ~usage (fun () ->
      match Runtime_options.parse ~research:true ~usage () with
      | options, [] when options.writable <> [] ->
          (* An editor's window writes only its own library; a session moving
             theories between libraries is a standalone research server's. *)
          raise (Runtime_options.Usage "--writable-library applies to graded_mcp --standalone, not the language server")
      | options, [] -> serve options
      | _, argument :: _ -> raise (Runtime_options.Usage (Printf.sprintf "unexpected argument %S" argument)))
