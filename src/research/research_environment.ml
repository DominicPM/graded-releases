[@@@warning "+4"]

(** What every research operation works against; see the interface. *)
open Graded
module J = Graded_wire.Json

(* A theory the service joined from checked imports and opened, held weakly
   with the imports it joined: slot 0 holds the theory and slot [i] the
   [i]th import, so that the entry lapses once any of them is collected. *)
type combination = {names : string list; opened : string list; held : Theory.t Weak.t; share : Research_handles.share}
type combinations = {lock : Mutex.t; mutable recent : combination list}

type t = {
  root : string;
  workspace : Workspace.t;
  libraries : Library.t option;
  base : Theory.t;
  backend : Theory_document.backend option;
  jobs : int;
  build : string;
  commit_source_limit : int;
  authority : Theory_loader.authority;
  state_lock : Mutex.t;
  renderings : Proof_tools.renderings;
  documents : Document_engine.document list Atomic.t;
  dependants : Research_dependants.t;
  editor : bool Atomic.t;
  before_install : string -> unit;
  after_install : string -> unit;
  after_remove : string -> unit;
  combinations : combinations;
}

let commit_source_limit () =
  let mib = match Sys.getenv_opt "GRADED_COMMIT_SOURCE_LIMIT_MB" with
    | None -> 64
    | Some value ->
        match int_of_string_opt value with
        | Some mib when mib >= 64 && mib <= 96 -> mib
        | Some _ | None -> invalid_arg "GRADED_COMMIT_SOURCE_LIMIT_MB must be an integer from 64 to 96" in
  mib * 1024 * 1024

let create ~jobs ?authority ?backend ?libraries ~before_install ?(after_install = ignore) ?(after_remove = ignore) ~build ~workspace base =
  {root = Workspace.root workspace; workspace; libraries; base; backend; jobs; build; commit_source_limit = commit_source_limit ();
   authority = (match authority with Some authority -> authority
       | None -> Theory_loader.authority ~source_exists:(Workspace.readable workspace) base);
   state_lock = Mutex.create (); renderings = Proof_tools.renderings ();
   documents = Atomic.make []; dependants = Research_dependants.create (); editor = Atomic.make false;
   before_install; after_install; after_remove; combinations = {lock = Mutex.create (); recent = []}}

(* Transport request state is domain-local. Every kernel-facing operation
   receives the captured control explicitly; no kernel reads this slot. *)
type request = {
  control : Search_control.t;
  trace : Search_control.event list ref;
  theory_steps : int ref;
  detailed : bool;  (* Whether the request records a structured trace and profile. *)
}

let active_request = Domain.DLS.new_key (fun () -> None)
let cancellation = Domain.DLS.new_key (fun () -> fun () -> false)
let activity_sink = Domain.DLS.new_key (fun () -> fun (_ : Theory_loader.activity) -> ())
let profile_sink = Domain.DLS.new_key (fun () -> (None : Theory_loader.profile_observer option))
let running_job = Domain.DLS.new_key (fun () -> (None : Research_scheduler.job option))
let requester = "a research request"
let active_control () = Option.map (fun request -> request.control) (Domain.DLS.get active_request)
let request_theory_steps () = Option.map (fun request -> request.theory_steps) (Domain.DLS.get active_request)

(* Library theories checked from source never draw on the request's steps:
   the loader gives each its own allowance, as the command-line checker does,
   so an import succeeds or fails regardless of how many dependants recent edits
   invalidated. The request only observes the steps they used. Loading them
   does take the request's wall time, which its seconds bound. *)
let count_theory_steps () =
  Option.map (fun request steps -> request.theory_steps := !(request.theory_steps) + steps) (Domain.DLS.get active_request)

(* A detailed request keeps at most this many trace events, each cut to at
   most this many bytes. *)
let trace_events = 128
let event_bytes = 2048

module For_test = struct
  type installed = Callbacks | Request
  let hook = Domain.DLS.new_key (fun () -> fun (_ : installed) -> ())
  let with_installed callback action =
    let previous = Domain.DLS.get hook in
    let restore () = Domain.DLS.set hook previous in
    Control_exception.cleanup_first ~finally:restore (fun () -> Domain.DLS.set hook callback; action ())
end

let with_callbacks ?job ?profile ~cancelled ~activity action =
  let previous_cancelled = Domain.DLS.get cancellation
  and previous_activity = Domain.DLS.get activity_sink
  and previous_job = Domain.DLS.get running_job
  and previous_profile = Domain.DLS.get profile_sink in
  let profile = Option.value ~default:previous_profile profile in
  let job = Option.value ~default:previous_job job in
  let restore () =
    Domain.DLS.set cancellation previous_cancelled;
    Domain.DLS.set activity_sink previous_activity;
    Domain.DLS.set profile_sink previous_profile;
    Domain.DLS.set running_job previous_job in
  Control_exception.cleanup_first ~finally:restore (fun () ->
      Domain.DLS.set cancellation cancelled;
      Domain.DLS.set activity_sink activity;
      Domain.DLS.set running_job job;
      Domain.DLS.set profile_sink profile;
      (Domain.DLS.get For_test.hook) For_test.Callbacks;
      (* A research request awaits every load it starts. *)
      Theory_scheduler.within (Theory_scheduler.awaited ()) action)

let with_request {Research_budget.steps; seconds; trace = detailed} action =
  match Domain.DLS.get active_request with
  | Some {control; trace; _} -> let result = action control in result, List.rev !trace
  | None ->
  (* Initialize/clear discarded local-report state before publishing a new
     request. Nested requests above preserve their enclosing scope. *)
  Proof_trace.clear_local ();
  let deadline = Deadline.after (float_of_int seconds) in
  let trace = ref [] and count = ref 0 in
  let current = ref None in
  let report (event : Search_control.event) =
    let event = {event with message = Text.truncate ~bytes:event_bytes event.message} in
    if not detailed then ()
    else if !count < trace_events then (incr count; trace := event :: !trace)
    else Option.iter Search_control.quiet !current in
  let cancelled = Domain.DLS.get cancellation in
  (* A request without tracing has no observer. Keeping a no-op sink here
     would make the loader classify every MCP request as traced and disable
     theory images even after detailed output is quiet. *)
  let control = Search_control.start {max_steps = steps; cancelled = (fun () -> cancelled () || Deadline.expired deadline);
                                      trace = if detailed then Some report else None} in
  current := Some control;
  if not detailed then Search_control.quiet control;
  let installed = Some {control; trace; theory_steps = ref 0; detailed} in
  let clear () = Domain.DLS.set active_request None; Proof_trace.clear_local () in
  let result = Control_exception.cleanup_first ~finally:clear (fun () ->
      Domain.DLS.set active_request installed;
      (Domain.DLS.get For_test.hook) For_test.Request;
      Search_control.observe control (fun () -> action control)) in
  result, List.rev !trace

(* A failed proof has no result branch to own its profile. Freeze only plain
   observations here: renderers may retain sources and can spend proof work or
   fail again under the exhausted request. Never force them during failure
   reporting. The exception travels only to the enclosing tool boundary. *)
type failed_trace = {cause : exn; backtrace : Printexc.raw_backtrace; trace : J.t; profile : J.t}
exception Traced_failure of failed_trace

let profile_nodes = 400

let failure_profile (report : Proof_trace.report) =
  let short = Text.truncate ~bytes:160 in
  let remaining = ref profile_nodes in
  let rec copy depth (span : Proof_trace.span) =
    decr remaining;
    let children = if depth >= 40 then [] else
        List.filter_map (fun child -> if !remaining <= 0 then None else Some (copy (depth + 1) child)) span.children in
      let outcome = match span.outcome with
      | Proof_trace.Failed message -> Proof_trace.Failed (short message)
      | Proof_trace.Exhausted message -> Proof_trace.Exhausted (short message)
      | (Running | Succeeded | Cancelled) as outcome -> outcome in
    {span with label = short span.label; location = short span.location;
               detail = (fun () -> ""); children; outcome;
               omitted = span.omitted + List.length span.children - List.length children} in
  let safe = {report with root = copy 0 report.root; rules = []; cycles = [];
                          hang = []; location = None} in
  let data = J.as_object (Proof_profile.json safe) in
  let data = ("detailsOmitted", J.Bool true) :: ("rulesTried", J.integer (List.fold_left (fun count (rule : Proof_trace.rule) ->
          if rule.attempts > 0 then count + 1 else count) 0 report.rules))
      :: List.remove_assoc "rulesTried" data in
  J.Object ["summary", J.String (Proof_profile.text ~max_lines:60 safe); "data", J.Object data]

let traced ?on_profile action =
  match Domain.DLS.get active_request with
  | None -> invalid_arg "a traced research step runs within a request"
  | Some {control; trace; detailed; _} ->
      let result = match on_profile with
        | Some deliver when detailed ->
            let result, report = Proof_trace.record ~level:Proof_trace.Events ~max_nodes:profile_nodes Proof_trace.Method "research"
                (fun () -> action control) in
            (match result with
             | Ok value ->
                 deliver (J.Object ["summary", J.String (Proof_profile.text ~max_lines:60 report); "data", Proof_profile.json report]);
                 value
             | Error (cause, backtrace) ->
                 let frozen = try
                     let profile = failure_profile report in
                     let trace = J.Array (List.map (fun (event : Search_control.event) ->
                         J.Object ["engine", J.String (Text.truncate ~bytes:160 event.engine);
                                   "message", J.String event.message]) (List.rev !trace)) in
                     Some (Traced_failure {cause; backtrace; trace; profile})
                   with Out_of_memory | Stack_overflow -> None in
                 match frozen with
                 | Some failure -> raise failure
                 | None -> Printexc.raise_with_backtrace cause backtrace)
        | _ -> action control in
      result, List.rev !trace

let unwrap = function Ok value -> value | Error diagnostic -> raise (Diagnostic.Rejected diagnostic)

type reading = (Theory_name.t -> (Source.t, string) result) * (unit -> (Theory_name.t * Source.t) list)

let capturing read =
  let captured = Hashtbl.create 64 and lock = Mutex.create () in
  let read name =
    let key = Theory_name.to_string name in
    match Mutex.protect lock (fun () -> Hashtbl.find_opt captured key) with
    | Some result -> result
    | None ->
        let result = read name in
        (* Readings of one name on several domains at once agree on the first. *)
        Mutex.protect lock (fun () -> match Hashtbl.find_opt captured key with
            | Some first -> first
            | None -> Hashtbl.add captured key result; result) in
  read, (fun () -> Mutex.protect lock (fun () -> Hashtbl.fold (fun name result values -> match result with
      | Ok source -> (Theory_name.of_string name, source) :: values | Error _ -> values) captured [])
      |> List.sort (fun (a, _) (b, _) -> String.compare (Theory_name.to_string a) (Theory_name.to_string b)))

(* The documents open in editors, each as the editor's buffer and as the
   source a check reads, which is the file itself while the buffer is saved:
   those this process is given and, without a live editor of its own, those
   every language server for the root reports, an editor that does not
   answer leaving its files to the disk. *)
let open_documents environment =
  let own = List.map (fun (document : Document_engine.document) -> document.name, document.buffer, document.source)
      (Atomic.get environment.documents) in
  if Atomic.get environment.editor then own
  else
    own @ (fst (Research_buffers.open_buffers ~root:environment.root ()) |> List.filter_map (fun {Research_buffers.uri; version; text} ->
        match Workspace.name_of_uri environment.workspace uri with
        | exception Invalid_argument _ -> None
        | name when List.exists (fun (held, _, _) -> Theory_name.to_string held = Theory_name.to_string name) own -> None
        | name ->
            (* A buffer that is not valid UTF-8 cannot be checked; its file is left to the disk. *)
            match Source.make ~uri ~version text with
            | exception Refusal.Refused _ -> None
            | buffer ->
                let source = match Workspace.read environment.workspace name with
                  | Ok saved when Source.text saved = text -> saved
                  | Ok _ | Error _ -> buffer in
                Some (name, buffer, source)))

let captured_read environment =
  let overlays = open_documents environment in
  let open_sources = Hashtbl.create (List.length overlays) in
  List.iter (fun (name, _, source) -> Hashtbl.replace open_sources (Theory_name.to_string name) source) overlays;
  capturing (fun name -> match Hashtbl.find_opt open_sources (Theory_name.to_string name) with
      | Some source -> Ok source
      | None -> Workspace.read environment.workspace name)

(* An open buffer equal to disk is checked as the disk source, but the
   editor numbers versions on its buffer. *)
let theory_of_uri environment uri =
  match Workspace.name_of_uri environment.workspace uri with
  | name -> name
  | exception Invalid_argument reason -> Tool_failure.invalid_argument reason

let index_roots environment = Research_dependants.workspace_roots environment.workspace

let editor_version environment source =
  List.find_map (fun (_, buffer, checked) ->
      if Source.uri checked = Source.uri source then Some (Source.version buffer) else None)
    (open_documents environment)
  |> Option.value ~default:(Source.version source)

let disk_read environment = capturing (Workspace.read environment.workspace)

(* A theory the loader checks from source imports the prelude without naming
   it; a theory assembled here, from imports alone, must name it, since no
   import exports its own private imports. A root without a prelude theory
   has none, as the loader's theories do not. *)
let with_prelude ((read, _) : reading) theory names =
  if not (Namespace.needs_prelude (Theory.name theory) (Theory.scope theory))
     || List.exists (fun name -> Theory_name.components name = Theory_name.components Namespace.prelude) names
     || Result.is_error (read Namespace.prelude) then names
  else Namespace.prelude :: names

let warn warning =
  (Domain.DLS.get activity_sink) (Theory_loader.Warned (Theory_name.of_string "Research", warning))

let workspace environment = Theory_loader.workspace environment.authority ~read:(Workspace.read environment.workspace)

let open_imports theory names =
  Theory.with_scope theory (List.fold_left (fun scope name ->
      Namespace.import ~opened:true ~public:false (Ident.of_string name) scope) (Theory.scope theory) names)

let load_through environment (read, sources) names =
  let base_name = Theory_name.to_string (Theory.name environment.base) in
  let imported = List.filter (fun name -> Theory_name.to_string name <> base_name) names in
  let checked = Theory_loader.shared_check ~jobs:environment.jobs ~concurrent_reads:true ?control:(active_control ())
      ?on_steps:(count_theory_steps ()) ~on_activity:(Domain.DLS.get activity_sink)
      ?on_profile:(Domain.DLS.get profile_sink) ~requester
      ?backend:environment.backend ~root_results:false ~proposals:[] environment.authority ~read imported |> unwrap in
  let theories = List.map (fun name ->
      if Theory_name.to_string name = base_name then environment.base else
        match List.find (fun (checked, _) -> Theory_name.components checked = Theory_name.components name) checked with
        | _, Ok entry -> entry.theory
        | _, Error (diagnostic, _) -> raise (Diagnostic.Rejected diagnostic)) names in
  theories, sources ()

let load_imports environment names = load_through environment (captured_read environment) names

let check_of requester theory = requester ^ "'s check of " ^ Theory_name.to_string theory

let processor_for theory = "a free processor to check " ^ Theory_name.to_string theory

(* The most combinations remembered at once, live or not; the least recently
   used is forgotten first. *)
let combination_limit = 16

let combine environment ~opened imports join =
  let names = List.map (fun (name, _) -> Theory_name.to_string name) imports in
  let live combination = Weak.check combination.held 0 in
  let matches combination =
    combination.names = names && combination.opened = opened
    && List.for_all Fun.id (List.mapi (fun index (_, theory) ->
        match Weak.get combination.held (index + 1) with
        | Some held -> held == theory
        | None -> false) imports) in
  let found () =
    let {recent; _} = environment.combinations in
    match List.find_opt matches recent with
    | None -> None
    | Some combination -> (match Weak.get combination.held 0 with
        | Some theory ->
            environment.combinations.recent <-
              combination :: List.filter (fun other -> other != combination && live other) recent;
            Some (theory, combination.share)
        | None -> None) in
  match Mutex.protect environment.combinations.lock found with
  | Some shared -> shared
  | None ->
      (* Joined outside the lock, which other requests need meanwhile; a
         request that joined the same imports first wins. *)
      let theory, bytes = join () in
      Mutex.protect environment.combinations.lock (fun () ->
          match found () with
          | Some shared -> shared
          | None ->
              let held = Weak.create (List.length imports + 1) in
              Weak.set held 0 (Some theory);
              List.iteri (fun index (_, imported) -> Weak.set held (index + 1) (Some imported)) imports;
              let share = Research_handles.part ~bytes in
              let kept = List.filter live environment.combinations.recent in
              environment.combinations.recent <-
                {names; opened; held; share} :: List.filteri (fun index _ -> index < combination_limit - 1) kept;
              theory, share)
