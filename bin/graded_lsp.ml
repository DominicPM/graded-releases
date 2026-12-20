(** A stdio LSP transport. One background domain checks immutable document
    jobs, and another the closed theories a client asked for, started while no
    open document waits; the main domain continues receiving edits and
    discards stale completions. Requests that replay proofs, such as hovers
    and proof states, are answered on a further domain, one at a time. *)
open Graded
open Graded_editor
open Graded_research
open Graded_wire

type running = {
  job : Lsp_session.job;
  cancelled : bool Atomic.t;
  superseded : bool Atomic.t;
  (** The document has changed since: the check stops once its imports have
      loaded, unless it is [cancelled] before. *)
  result : Lsp_session.outcome option Atomic.t;
  progress : Theory_document.progress option Atomic.t;  (** The latest report not yet sent. *)
  imports : Lsp_session.loading option Atomic.t;  (** The latest tally of its imports not yet sent. *)
  domain : unit Domain.t;
}

(* A request that replays proofs, answered on a domain of its own over the
   session as it stood when it arrived, so that the loop goes on receiving
   edits meanwhile; such requests are answered one at a time, in order. *)
type query = {
  id : Json.t;
  stopped : bool Atomic.t;  (** The client cancelled the request. *)
  answer : (cancelled:(unit -> bool) -> Json.t list);
}

type answering = { query : query; messages : Json.t list option Atomic.t; replayer : unit Domain.t }

(* A check of closed theories, beside which open documents are checked. *)
type background = {
  stop : bool Atomic.t;
  ended : Lsp_session.background_outcome option Atomic.t;
  checker : unit Domain.t;
}

(* While a check runs, the main loop wakes this often to send its progress;
   reports of what the shared cache has published are sent at most this
   often too. *)
let progress_interval = 0.1

(* How long edits must pause before an edited document is checked again. *)
let debounce = 0.3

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
        | Some id, None -> Lsp_json.error id (-32603) (Lsp_json.sentence ("the reply could not be encoded: " ^ reason))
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

let serve (options : Runtime_options.t) =
  let setup = Runtime_options.setup options in
  let {Runtime_options.workspace; base; backend; theory_images; _} = setup in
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
  let authority = Theory_loader.authority ~source_exists:(Workspace.readable workspace) ?verifier:(Runtime_options.verifier setup) base in
  (* Research shares the editor's warm cache and job count: a theory the
     editor has checked loads into a research context without rechecking. *)
  let build = Graded_build.Build_identity.digest in
  let proof_cache = Option.map (fun _ -> options.artefact_cache) theory_images in
  let identify = identify_server ~build ~proof_cache in
  let research = Research_service.create ~jobs:options.jobs ?grace:options.research_grace ~authority ?theory_images
      ~backend:(backend ()) ~build ~root:options.root base in
  (* A restarted editor's previous server may still be exiting, and a server
     for the same folder in another window keeps the root while it runs.
     Meanwhile this one checks and edits, and takes over agents' attachment
     as soon as the root is released. *)
  let research_claim = Research_socket.claim ~root:options.root ~build
      ~report:(fun message -> Stderr_line.print ("graded_lsp: " ^ message))
      ~buffers:(Research_service.buffers research) ~unsaved:(Research_service.unsaved research)
      (fun () -> Research_service.tools research) in
  (* Whether or not it holds the editor endpoint, the server tells the
     research of every process for the root which of its buffers are
     unsaved, so that none applies an edit over them. *)
  let window = match Research_socket.open_window ~root:options.root ~buffers:(Research_service.buffers research)
                 ~unsaved:(Research_service.unsaved research) () with
    | window -> Some window
    | exception (Unix.Unix_error _ | Failure _ as error) ->
        Stderr_line.print ("graded_lsp: research in other processes cannot see this editor's unsaved buffers: "
                           ^ Printexc.to_string error);
        None in
  let session = ref (Lsp_session.create ~authority ~read:(Workspace.read workspace) ~name_of_uri:(Workspace.name_of_uri workspace) base) in
  let running = ref None in
  (* The checking domain writes one byte here when it finishes, so the main
     loop sleeps until either input or a result arrives. *)
  let wake_read, wake_write = Unix.pipe ~cloexec:true () in
  (* While no check of its own runs, the loop also wakes when a theory is
     published into the shared authority, as research does, so that
     graded/theories reports it at once. At most one such byte is pending. *)
  let idle = Atomic.make true and woken = Atomic.make false in
  Theory_loader.on_publish authority (fun () ->
      if Atomic.get idle && Atomic.compare_and_set woken false true then
        ignore (Unix.write_substring wake_write "p" 0 1));
  Research_service.attach_editor research;
  let install (state, messages) = session := state;
    Research_service.set_documents research (Lsp_session.documents state); List.iter send messages in
  (* A check waiting for research to release the shared authority observes its
     cancellation once woken. *)
  let cancel worker = Atomic.set worker.cancelled true; Theory_loader.wake authority in
  (* No edit has arrived for [debounce] seconds after this time. *)
  let settled = ref 0. in
  let quiet () = Unix.gettimeofday () >= !settled in
  (* A check no longer current gives up its document's own commands at once,
     and its imports too unless they are still wanted, which is judged once
     edits pause, so that typing parses no import header: what the check
     loads is then what the next check of the document would load. *)
  let supersede worker =
    if not (Atomic.exchange worker.superseded true) then Theory_loader.wake authority;
    if quiet () && not (Atomic.get worker.cancelled) then
      match Lsp_session.relevance !session worker.job with
      | Lsp_session.Irrelevant -> cancel worker
      | Relevant | Imports_relevant -> () in
  (* Reports of what the shared cache has published, which reading its
     outcomes makes costly, are sent at most every [progress_interval]. *)
  let followed = ref (-1) and refreshed = ref neg_infinity in
  let follow () =
    let revision = Theory_loader.revision authority in
    let now = Unix.gettimeofday () in
    if revision <> !followed && now -. !refreshed >= progress_interval then (
      followed := revision; refreshed := now;
      let state, messages = Lsp_session.refresh !session in
      session := state; List.iter send messages) in
  let stop checker = Atomic.set checker.stop true; Theory_loader.wake authority in
  let background = ref None in
  let queries = Queue.create () and answering = ref None in
  let reap_query () =
    Option.iter (fun answering -> Atomic.set answering.query.stopped true; Domain.join answering.replayer) !answering;
    answering := None in
  let reap () =
    reap_query ();
    Option.iter (fun worker -> cancel worker; Domain.join worker.domain) !running;
    running := None;
    Option.iter (fun checker -> stop checker; Domain.join checker.checker) !background;
    background := None in
  (* The root is released first, so that a successor can serve agents while
     this server's own checks, research and attached sessions wind down. *)
  let release_root () =
    try Research_socket.abandon research_claim with error when not (Control_exception.is_control error) ->
      Stderr_line.print ("graded_lsp: releasing the research socket failed: " ^ Printexc.to_string error) in
  Fun.protect ~finally:(fun () -> release_root (); reap (); Research_service.close research;
      Option.iter Research_socket.close (Research_socket.claimed research_claim);
      Option.iter Research_socket.close_window window;
      close_out_noerr protocol; Unix.close wake_read; Unix.close wake_write) (fun () ->
      let inbox = Queue.create () in
      (* An oversized frame's header still marks the next frame's boundary,
         so the frame is skipped and the connection continues. *)
      let oversized size =
        Queue.push (Error (-32600, Printf.sprintf "a message of %d bytes exceeds the %d-byte limit and was ignored" size limit)) inbox in
      let decoder = Limits.decoder ~on_oversized:oversized Limits.editor in
      let buffer = Bytes.create 32768 in
      let eof = ref false and failed = ref false in
      let read_input timeout =
        let ready, _, _ = try Unix.select [Unix.stdin; wake_read] [] [] timeout
          with Unix.Unix_error (Unix.EINTR, _, _) -> [], [], [] in
        if List.mem wake_read ready then (
          Atomic.set woken false;
          ignore (Unix.read wake_read buffer 0 (Bytes.length buffer)));
        if List.mem Unix.stdin ready && not !failed then (
          let count = Unix.read Unix.stdin buffer 0 (Bytes.length buffer) in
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
              Queue.push (try Ok (Limits.parse Limits.editor body) with Json.Error error -> Error (-32700, error.message)) inbox)
              bodies) in
      let cancelled id =
        if not !eof then read_input 0.;
        Queue.fold (fun found message -> found || match message with
          | Ok message ->
              (try Json.member "method" message = Json.String "$/cancelRequest"
                   && Json.member "id" (Json.member "params" message) = id
               with Json.Schema _ -> false)
          | Error _ -> false) false inbox in
      while not !eof && not !failed && Lsp_session.exit_code !session = None do
        (match !running with
         | None -> ()
         | Some worker ->
             if not (Lsp_session.current !session worker.job) then supersede worker;
             (* A check out of view gives way to the document in view. *)
             if not (Atomic.get worker.cancelled) && Lsp_session.preempted !session worker.job then cancel worker;
             Lsp_session.attend !session worker.job;
             Option.iter (fun tally ->
                 let state, messages = Lsp_session.importing !session worker.job tally in
                 session := state; List.iter send messages) (Atomic.exchange worker.imports None);
             Option.iter (fun report -> List.iter send (Lsp_session.progress !session worker.job report))
               (Atomic.exchange worker.progress None);
             match Atomic.get worker.result with
             | None -> ()
             | Some outcome ->
                 Domain.join worker.domain;
                 running := None;
                 install (Lsp_session.finish !session outcome));
        (match !background with
         | None -> ()
         | Some checker ->
             if not (Lsp_session.background_current !session) then stop checker;
             match Atomic.get checker.ended with
             | None -> ()
             | Some outcome ->
                 Domain.join checker.checker;
                 background := None;
                 install (Lsp_session.finish_background !session outcome));
        (match !answering with
         | Some current when Option.is_some (Atomic.get current.messages) ->
             Domain.join current.replayer;
             answering := None;
             List.iter send (Option.get (Atomic.get current.messages))
         | Some _ | None -> ());
        if Option.is_none !answering && not (Queue.is_empty queries) then (
          let query = Queue.pop queries in
          let messages = Atomic.make None in
          (* The session answers every failure it can confine; any other
             reaches the loop when it joins the domain. *)
          let replay () = Fun.protect ~finally:(fun () ->
              ignore (Atomic.compare_and_set messages None (Some []));
              ignore (Unix.write_substring wake_write "q" 0 1))
              (fun () -> Atomic.set messages (Some (query.answer ~cancelled:(fun () -> Atomic.get query.stopped)))) in
          match Domain_budget.spawn replay with
          | replayer -> answering := Some {query; messages; replayer}
          | exception error when Control_exception.confined error ->
              send (Lsp_json.error query.id (-32603) (Lsp_json.sentence ("The request could not start: " ^ Printexc.to_string error))));
        (* What the checks, and other users of the shared cache, have
           published so far. *)
        follow ();
        (* An edited document is checked again once edits pause; a check of
           closed theories goes on meanwhile. *)
        if Option.is_none !running && quiet () then (
          let state, job, messages = Lsp_session.next !session in
          install (state, messages);
          Option.iter (fun job ->
              let cancelled = Atomic.make false and superseded = Atomic.make false and imported = Atomic.make false
              and result = Atomic.make None and progress = Atomic.make None and imports = Atomic.make None in
              (* Whatever ends the check, it ends with an outcome and wakes
                 the loop, so that the document is never left checking. *)
              let check () =
                let cancelled () = Atomic.get cancelled || (Atomic.get superseded && Atomic.get imported) in
                let control = Search_control.start {Search_control.default with cancelled} in
                let outcome = try Lsp_session.run ~jobs:options.jobs ~control ~backend:(backend ())
                      ~on_progress:(fun report -> Atomic.set progress (Some report))
                      ~on_imports:(fun tally -> Atomic.set imports (Some tally))
                      ~on_imported:(fun () -> Atomic.set imported true) job ~read:(Workspace.read workspace)
                  with error when error != Sys.Break -> Lsp_session.failed_check job error in
                Atomic.set result (Some outcome);
                ignore (Unix.write_substring wake_write "x" 0 1) in
              match Domain_budget.spawn check with
              | domain -> running := Some {job; cancelled; superseded; result; progress; imports; domain}
              | exception error when Control_exception.confined error ->
                  install (Lsp_session.finish !session (Lsp_session.failed_check job error))) job);
        if Option.is_none !running && Option.is_none !background then (
          let state, check, messages = Lsp_session.next_background !session in
          install (state, messages);
          Option.iter (fun check ->
              let stop = Atomic.make false and ended = Atomic.make None in
              let run () =
                let control = Search_control.start {Search_control.default with cancelled = (fun () -> Atomic.get stop)} in
                let outcome = try Lsp_session.run_background ~jobs:options.jobs ~control ~backend:(backend ())
                      check ~read:(Workspace.read workspace)
                  with error when error != Sys.Break -> Lsp_session.failed_background check error in
                Atomic.set ended (Some outcome);
                ignore (Unix.write_substring wake_write "b" 0 1) in
              match Domain_budget.spawn run with
              | checker -> background := Some {stop; ended; checker}
              | exception error when Control_exception.confined error ->
                  install (Lsp_session.finish_background !session (Lsp_session.failed_background check error))) check);
        let checking = Option.is_some !running || Option.is_some !background in
        Atomic.set idle (not checking);
        (* Sleep until input arrives or a running check finishes, waking
           meanwhile to report its progress, to follow the shared cache once
           its report is due, and to check an edited document once edits
           have paused. Until it holds the research socket, the loop also
           wakes to try again for it. *)
        let claiming = Research_socket.pursue research_claim in
        if Queue.is_empty inbox && not !eof
           && Option.fold ~none:true ~some:(fun worker -> Option.is_none (Atomic.get worker.result)) !running
           && Option.fold ~none:true ~some:(fun checker -> Option.is_none (Atomic.get checker.ended)) !background
           && Option.fold ~none:(Queue.is_empty queries) ~some:(fun current -> Option.is_none (Atomic.get current.messages)) !answering
        then (
          let now = Unix.gettimeofday () in
          let waits = (if checking then [progress_interval] else [])
            @ (if Theory_loader.revision authority <> !followed then [progress_interval -. (now -. !refreshed)] else [])
            @ (if Option.is_none !running && not (quiet ()) then [!settled -. now] else [])
            @ Option.to_list claiming in
          read_input (match waits with [] -> -1. | first :: rest -> Float.max 0.001 (List.fold_left Float.min first rest)));
        (* A request may poll for its cancellation, reading further input into
           the inbox; those messages are then handled in order. *)
        while not (Queue.is_empty inbox) && Lsp_session.exit_code !session = None do
          match Queue.pop inbox with
          | Error (code, message) ->
              (* The message may have been an edit, which the open
                 documents no longer reflect. *)
              let text = Lsp_json.sentence message in
              send (Lsp_json.error Json.Null code text);
              send (Lsp_json.log Lsp_json.Error text);
              install (Lsp_session.dropped !session message)
          | Ok message ->
              let method_ = try Json.member_opt "method" message with Json.Schema _ -> None in
              if method_ = Some (Json.String "textDocument/didChange") then
                settled := Unix.gettimeofday () +. debounce;
              (* A cancellation reaches a request answered or waiting
                 on the replaying domain too. *)
              (try
                 if method_ = Some (Json.String "$/cancelRequest") then (
                   let target = Json.member "id" (Json.member "params" message) in
                   Option.iter (fun current -> if current.query.id = target then Atomic.set current.query.stopped true) !answering;
                   Queue.iter (fun query -> if query.id = target then Atomic.set query.stopped true) queries)
               with Json.Schema _ -> ());
              match Lsp_session.deferred !session message with
              | Some (state, answer) ->
                  install (state, []);
                  Queue.push {id = Json.member "id" message; stopped = Atomic.make false; answer} queries
              | None ->
                  let state, replies = Lsp_session.receive ~cancelled !session message in
                  let replies = if method_ = Some (Json.String "initialize") then List.map identify replies else replies in
                  install (state, replies)
        done
      done;
      if !failed then 1 else
      match Lsp_session.exit_code !session with Some code -> code | None -> if Lsp_session.stopping !session then 0 else 1)

let () =
  let usage = "graded_lsp [--root DIRECTORY] [--jobs N] [--ml-sdk DIRECTORY] [--ocamlc PROGRAM] [--ml-timeout SECONDS]\
               \ [--research-grace SECONDS]" in
  Runtime_options.main ~program:"graded_lsp" ~workload:Checking ~usage (fun () ->
      match Runtime_options.parse ~research:true ~usage () with
      | options, [] -> serve options
      | _, argument :: _ -> raise (Runtime_options.Usage (Printf.sprintf "unexpected argument %S" argument)))
