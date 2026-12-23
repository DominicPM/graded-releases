[@@@warning "+4"]

(** Protocol lifecycle and source synchronisation never certify proofs. The
    document engine alone supplies checked, version-current query snapshots. *)
open Graded
open Graded_wire.Json

module Uris = Stdlib.Set.Make (String)

module By_uri = Stdlib.Map.Make (String)

module By_name = Stdlib.Map.Make (String)

type lifecycle = Starting | Running | Shutdown | Exited of int

type imports = { checked : int; total : int; current : Theory_name.t list }

type discovery = { read : int; found : int; latest : Theory_name.t }

type loading = Discovering of discovery | Importing of imports

(* What [graded/theories] last said of a theory: its state, the URIs of its
   imports and, once its retained outcome is [outdated], that outcome's
   verdict and the URI of the import whose change outdated it, if not its
   own file's. *)
type theory = { state : string; imports : string list; verdict : string option; changed : string option }

(* What [graded/theories] says of the theories the shared cache retains,
   apart from those open documents decide, and what it was computed from:
   the cache's revision, the stale marks and the open documents' theories
   with their URIs. [index] holds every retained outcome by theory name; it
   is never changed once built. *)
type retained_observation = {
  name : Theory_name.t;
  source : Source.t;
  passed : bool;
  imports : Theory_name.t list;
  changed : Theory_name.t list;
}

type library = {
  revision : int;
  stale : Source.t By_name.t;
  opened : (string * string) list;
  index : (string, retained_observation) Hashtbl.t;
  theories : theory By_uri.t;
}

(* Whether a retained outcome still describes its theory. *)
type currency = Current | File_changed | Import_changed of Theory_name.t

(* Per-version derived data. Entries are replaced when the URI's source
   changes, so the table only ever saves recomputation. *)
type features = { text : Document_text.t; folding : Graded_wire.Json.t Lazy.t; header : Uris.t Lazy.t }

(* The closed theories asked to be checked, in order, with their URIs; [names]
   are their theory names, so that asking again is noticed at once. A theory
   is [alone] once a check of several together could not discover all of
   theirs: it is then checked by itself, so that its failure is its own. *)
type request = { theory : Theory_name.t; uri : string; alone : bool }

type queue = { front : request list; back : request list; names : Uris.t }

(* An open document the server keeps but does not check, with the error
   published on it: it has no theory name, is too large, or its text could
   not be followed. *)
type held = {
  source : Source.t;
  diagnostic : Diagnostic.t;
  synced : bool;
  (** Whether [source] is the editor's text. A document whose edits could not
      be followed keeps its last known text, which no feature describes, and
      resumes from the next full-text change. *)
}

type job = {
  name : Theory_name.t;
  source : Source.t;  (** The editor's buffer. *)
  basis : Source.t;  (** The source checked: the buffer, or the same text on disk. *)
  work : Document_engine.job;
  overlays : (Theory_name.t * Source.t) list;  (** Every open document's checked source. *)
  header : Uris.t Lazy.t;  (** The theories [basis] imports, forced only on the main domain. *)
  disk_revision : int;
  demand : Theory_scheduler.demand;
  (** Awaited once the document is the one in view, speculative until then. *)
}

(** What the client asked for, and our outstanding request of it. *)
type client = {
  related : bool;
  semantic_refresh : bool;
  refresh_serial : int;
  refresh_pending : string option;
  (** The JSON-RPC id of our outstanding [workspace/semanticTokens/refresh]
      request; at most one is outstanding at a time. *)
}

(** What is kept about open documents beside their checks. *)
type views = {
  crashed : (Source.t * Diagnostic.t) By_uri.t;
  (** Checks stopped by an unexpected exception, by URI. An entry applies only
      while its source is still the document's current, unfinished snapshot. *)
  last_checked : Queries.t By_uri.t;
  (** The most recent checked view of each open document, kept through edits
      so that hover, definition and completion can answer while typing. *)
  imported : (Source.t * Diagnostic.t) By_uri.t;
  (** Failures in an import, relocated to the importing document's clause. *)
  features : (string, features) Hashtbl.t;
  (** Tokens and folds of each open document's current version, computed on
      first use. Only the main domain reads it. *)
  held : held By_uri.t;
  (** Open documents that are never checked, by URI. They receive
      syntax-only features while their text is known. *)
}

(** The theories checked on request without being open. *)
type closed = {
  authority : Theory_loader.authority option;
  read : (Theory_name.t -> (Source.t, string) result) option;
  (** The workspace's files, to tell whether a closed buffer's outcome also
      describes its file. *)
  dependants : poll:(unit -> unit) -> Theory_name.t -> Theory_name.t list;
  (** The workspace's theories a rename in one could reach. *)
  queued : queue;
  (** Closed theories a client asked to be checked ([graded/check]). *)
  background : request list;
  (** The closed theories being checked together, if any. *)
  withdrawn : bool;
  (** Whether the client has cancelled the closed theories being checked,
      which are then neither reported nor asked for again. *)
  asked : int;
  finished : int;
  (** How many closed theories have been asked for since none was waiting,
      and how many of them have been checked. *)

}

(** What [graded/theories] last said, and what has changed since. *)
type library_report = {
  stale : Source.t By_name.t;
  (** By theory name, a retained outcome whose file has since changed on disk:
      it no longer describes the theory, until the theory is checked again. *)
  reported : theory By_uri.t;
  (** Every theory's state as [graded/theories] last reported it. *)
  library : library option;
  (** The retained theories as last computed, while still current. *)
  documented : Uris.t;
  (** The theories whose state open documents decided at the last report. *)
}

(** What is known of the files on disk. *)
type files = {
  disk : Source.t option By_uri.t;
  (** The file of each open document as last read, if it could be: a buffer
      with its text checks the disk source itself, which other loads read
      too, so that they share one check of it. *)
  disk_revision : int;
  (** How many file-change notifications have changed what checks read. *)
}

(** Proof search within one session. *)
type search = {
  renderings : Proof_tools.renderings;
  (** Statements rendered by earlier searches, reused in the same context. *)
  search_work : int;
}

type t = {
  engine : Document_engine.t;
  name_of_uri : string -> Theory_name.t;
  lifecycle : lifecycle;
  paused : Uris.t;
  generation : int;
  active : string option;
  loading : (job * loading) option;
  (** The running check's latest tally of its imports, until its outcome is
      finished: its document's status repeats it for as long as the check
      loads what the document imports. *)
  client : client;
  views : views;
  closed : closed;
  reports : library_report;
  files : files;
  search : search;
}

type relevance = Relevant | Imports_relevant | Irrelevant

(* Why a check stopped without an outcome, confined to its one document: a
   defect of the checker, described, or a resource the document exhausted. *)
type stopped = Fault of string | Exhausted of Control_exception.exhaustion

type outcome = {
  job : job;
  result : (Document_engine.outcome, stopped) result;
  sources : (Theory_name.t * Source.t) list;
  (** Every theory source the check read, open buffers included, so that a
      failure in an import can be traced back to an import clause. *)
}

exception Request_error of int * string

(* The closed-theory queue: appended to, taken from the front, and pushed
   back onto the front when a check must be retried one theory at a time. *)
let enqueue queue request =
  {queue with back = request :: queue.back; names = Uris.add (Theory_name.to_string request.theory) queue.names}

let requeue queue requests =
  {queue with front = requests @ queue.front;
              names = List.fold_left (fun names request -> Uris.add (Theory_name.to_string request.theory) names) queue.names requests}

let rec dequeue queue = match queue.front, queue.back with
  | [], [] -> None
  | [], back -> dequeue {queue with front = List.rev back; back = []}
  | request :: front, back -> Some (request, {front; back; names = Uris.remove (Theory_name.to_string request.theory) queue.names})

let queued_requests queue = queue.front @ List.rev queue.back

let is_queued queue name = Uris.mem (Theory_name.to_string name) queue.names

let empty_queue = {front = []; back = []; names = Uris.empty}

let create ?authority ?read ?(dependants = fun ~poll:_ _ -> []) ?(search_work = Proof_tools.default_work) ~name_of_uri base =
  {engine = Document_engine.create ?authority base;
   name_of_uri;
   lifecycle = Starting;
   paused = Uris.empty;
   generation = 0;
   active = None;
   loading = None;
   client = {related = false; semantic_refresh = false; refresh_serial = 0; refresh_pending = None};
   views = {crashed = By_uri.empty; last_checked = By_uri.empty; imported = By_uri.empty; held = By_uri.empty; features = Hashtbl.create 16};
   search = {renderings = Proof_tools.renderings (); search_work};
   closed = {authority; read; dependants; queued = empty_queue; background = []; withdrawn = false; asked = 0; finished = 0};
   reports = {stale = By_name.empty; reported = By_uri.empty; library = None; documented = Uris.empty};
   files = {disk = By_uri.empty; disk_revision = 0}}

let stopping state = match state.lifecycle with Shutdown | Exited _ -> true | Starting | Running -> false

let exit_code state = match state.lifecycle with Exited code -> Some code | Starting | Running | Shutdown -> None

(* How many of the theories a tally's check is checking a status names:
   the earliest begun, which have run longest, and then only how many more
   there are, so that a status stays small however many processors check. *)
let named_theories = 3

let imports_json {checked; total; current} =
  let rec first count = function
    | name :: rest when count < named_theories -> String (Theory_name.to_string name) :: first (count + 1) rest
    | _ -> [] in
  let named = first 0 current in
  Object ["checked", integer checked; "total", integer total; "current", Array named;
          "more", integer (List.length current - List.length named)]

let discovery_json {read; found; latest} =
  Object ["read", integer read; "found", integer found; "latest", String (Theory_name.to_string latest)]

(* A [failed] document that was never checked says why: it is [held], as
   when it has no theory name, or checking it [crashed]. A [pending] document
   names the document whose check it waits behind, and a [checking] one, or
   a [pending] one whose superseded check still loads its imports, may say
   how far they have been discovered or loaded. *)
let status_of ?reason ?behind ?imports source generation state =
  Lsp_json.notification "graded/status" (Object (["uri", String (Source.uri source);
      "version", integer (Source.version source); "generation", integer generation; "state", String state]
      @ Option.fold ~none:[] ~some:(fun (kind, (diagnostic : Diagnostic.t)) ->
          ["reason", Object ["kind", String kind; "message", String (Lsp_json.sentence diagnostic.message)]]) reason
      @ Option.fold ~none:[] ~some:(fun uri -> ["queuedBehind", String uri]) behind
      @ (match imports with
          | Some (Discovering discovery) -> ["discovery", discovery_json discovery]
          | Some (Importing imports) -> ["imports", imports_json imports]
          | None -> [])))

let crash state (document : Document_engine.document) =
  match By_uri.find_opt (Source.uri document.source) state.views.crashed with
  | Some (source, diagnostic) when source == document.buffer && document.status = Checking -> Some diagnostic
  | _ -> None

(* The open document being checked, if any: the server checks one at a time,
   so every other pending document waits behind it. A paused document's
   check, or one that crashed, no longer runs. *)
let running state = List.find_opt (fun (document : Document_engine.document) ->
    document.status = Checking && not (Uris.mem (Source.uri document.source) state.paused)
    && Option.is_none (crash state document)) (Document_engine.documents state.engine)

(* The document a running check that is no longer current was superseded
   by, if only an edit of the document's text did so: the document waits
   to be checked again, and everything else the check reads, the other open
   documents and the files, is as it captured them. Whether the edit kept
   every import is left to {!relevance}, which reads the new text's header. *)
let superseded state job =
  if stopping state || Uris.mem (Source.uri job.source) state.paused || state.files.disk_revision <> job.disk_revision then None
  else
    let documents = Document_engine.documents state.engine in
    let captured (document : Document_engine.document) = List.exists (fun (name, source) ->
        Theory_name.to_string name = Theory_name.to_string document.name && source == document.source) job.overlays in
    match Document_engine.find state.engine job.name with
    | Some document when document.status = Pending && document.source != job.basis
                         && Source.uri document.buffer = Source.uri job.source
                         && List.length documents = List.length job.overlays
                         && List.for_all (fun (other : Document_engine.document) ->
                             Theory_name.to_string other.name = Theory_name.to_string job.name || captured other) documents ->
        Some document
    | Some _ | None -> None

(* The tally of the running check loading this document's imports: the
   document's own check, or, while the document waits, the check its edit
   superseded, which goes on loading what the document imports. *)
let loading state (document : Document_engine.document) =
  match state.loading with
  | Some (job, imports) when Source.uri job.source = Source.uri document.buffer ->
      let reporting = match document.status with
        | Checking -> document.buffer == job.source
        | Pending -> Option.is_some (superseded state job)
        | Checked _ | Failed _ -> false in
      if reporting then Some imports else None
  | _ -> None

(* A paused document that has not finished checking is [paused]; one whose
   check finished keeps that result, which pausing leaves valid. *)
let status state (document : Document_engine.document) =
  let paused = Uris.mem (Source.uri document.source) state.paused in
  let name = match document.status with
    | (Pending | Checking) when paused -> "paused"
    | Pending -> "pending" | Checking -> "checking" | Checked _ -> "checked" | Failed _ -> "failed" in
  let behind = if document.status = Pending && not paused
    then Option.map (fun (other : Document_engine.document) -> Source.uri other.source) (running state)
    else None in
  let imports = if paused then None else loading state document in
  status_of ?behind ?imports document.buffer state.generation name

(* How far checking has reached, as the state of each command in source
   order: [checked], [checking], [pending] or [failed]. *)
let progress_of source generation commands =
  Lsp_json.notification "graded/progress" (Object ["uri", String (Source.uri source);
      "version", integer (Source.version source); "generation", integer generation;
      "commands", Array (List.map (fun (range, state) ->
          Object ["range", Lsp_json.range range; "state", String state]) commands)])

let same_version a b = Source.uri a = Source.uri b && Source.version a = Source.version b

(* The final state of each command of a checked or failed document: the
   failed command is the only one marked, and the ones after it never ran. A
   document that failed before its commands ran, as in an import, fails
   throughout. *)
let settled (document : Document_engine.document) = match document.status with
  | Checked {checked = Some checked; _} ->
      Some (List.map (fun command -> Theory_syntax.extent command, "checked") checked.document.commands)
  | Checked {checked = None; _} -> Some [Source.whole document.source, "checked"]
  | Failed {prefix = Some prefix; _} when same_version prefix.failed_command.source document.source ->
      let failed = prefix.failed_command in
      Some (List.filter_map (fun command ->
          let range = Theory_syntax.extent command in
          if range.stop <= failed.start then Some (range, "checked")
          else if range.start >= failed.stop then Some (range, "pending")
          else None) prefix.document.commands @ [failed, "failed"]
            |> List.stable_sort (fun ((a : Source.range), _) ((b : Source.range), _) -> compare a.start b.start))
  | Failed _ -> Some [Source.whole document.source, "failed"]
  | Pending | Checking -> None

let diagnostics source values = Lsp_json.notification "textDocument/publishDiagnostics" (Object [
    "uri", String (Source.uri source); "version", integer (Source.version source); "diagnostics", Array values])

(* The status of every document waiting to be checked again. Its published
   diagnostics stand until its next result replaces them: a dependant's are
   still those of its unchanged text, and an edited document's move with the
   editor's text meanwhile. *)
let invalidated state = Document_engine.documents state.engine |> List.filter_map (fun document ->
    if document.Document_engine.status = Pending then Some (status state document) else None)

(* Once something other than its own text, such as a changed import, makes
   a document wait to be checked again, its recent view no longer describes
   it, and would only keep the previous generation of its imports alive. *)
let forget_invalidated ?own before state =
  let waiting engine = List.filter_map (fun (document : Document_engine.document) ->
      if document.status = Pending then Some (Source.uri document.buffer) else None) (Document_engine.documents engine) in
  let waited = Uris.of_list (waiting before) in
  let last_checked = List.fold_left (fun last_checked uri ->
      if Uris.mem uri waited || Some uri = own then last_checked else By_uri.remove uri last_checked)
      state.views.last_checked (waiting state.engine) in
  {state with views = {state.views with last_checked}}

let observations state = match state.closed.authority with
  | Some authority -> Theory_loader.observations authority
  | None -> []

let observation state name = List.find_opt (fun (observed : Theory_loader.observation) ->
    Theory_name.to_string observed.name = Theory_name.to_string name) (observations state)

(* A theory's retained outcome no longer describes its file. *)
let outdate state name = match observation state name with
  | Some observed -> {state with reports = {state.reports with stale = By_name.add (Theory_name.to_string name) observed.source state.reports.stale}}
  | None -> state

(* After its file changed on disk, whether each theory's retained outcome
   still describes it: one whose text the file no longer has is outdated,
   and one whose text it has again, as after a touch or an undone change, is
   current. The retained outcomes are read once for all of them. *)
let observe_files state read names =
  let index = Hashtbl.create 64 in
  if names <> [] then
    List.iter (fun (observed : Theory_loader.observation) ->
        Hashtbl.replace index (Theory_name.to_string observed.name) observed) (observations state);
  let stale = List.fold_left (fun stale name ->
      let key = Theory_name.to_string name in
      match Hashtbl.find_opt index key with
      | None -> stale
      | Some (observed : Theory_loader.observation) ->
          match read name with
          | Ok disk when String.equal (Source.text disk) (Source.text observed.source) -> By_name.remove key stale
          | Ok _ | Error _ -> By_name.add key observed.source stale) state.reports.stale names in
  {state with reports = {state.reports with stale}}

(* The state [graded/theories] reports for an open document, as
   [graded/status] names it. *)
let document_state state (document : Document_engine.document) =
  if Option.is_some (crash state document) then "failed" else
  match document.status with
  | (Pending | Checking) when Uris.mem (Source.uri document.source) state.paused -> "paused"
  | Pending -> "pending" | Checking -> "checking" | Checked _ -> "checked" | Failed _ -> "failed"

(* The URI of a theory: its retained outcome's, or else its open document's. *)
let uri_of state (index : (string, retained_observation) Hashtbl.t) name =
  match Hashtbl.find_opt index (Theory_name.to_string name) with
  | Some observation -> Some (Source.uri observation.source)
  | None -> Option.map (fun (document : Document_engine.document) -> Source.uri document.source)
              (Document_engine.find state.engine name)

(* Every theory whose outcome the shared cache retains, by URI, as
   [graded/theories] reports it unless an open document decides its state:
   [outdated] once its text has changed on disk or an import's outcome has
   changed or is itself outdated. *)
let retained_theories state (index : (string, retained_observation) Hashtbl.t) observed =
  let memo = Hashtbl.create 64 in
  let rec currency key = match Hashtbl.find_opt memo key with
    | Some known -> known
    | None ->
        match Hashtbl.find_opt index key with
        | None -> Current
        | Some (observation : retained_observation) ->
            Hashtbl.replace memo key (Import_changed observation.name);
            let known = match By_name.find_opt key state.reports.stale, observation.changed with
              | Some source, _ when source == observation.source -> File_changed
              | _, name :: _ -> Import_changed name
              | _, [] ->
                  match List.find_opt (fun name -> currency (Theory_name.to_string name) <> Current) observation.imports with
                  | Some name -> Import_changed name
                  | None -> Current in
            Hashtbl.replace memo key known;
            known in
  let uri_of = uri_of state index in
  let imports dependencies = List.filter_map uri_of dependencies in
  List.fold_left (fun known (observation : retained_observation) ->
      let verdict = if observation.passed then "checked" else "failed" in
      let imports = imports observation.imports in
      let theory = match currency (Theory_name.to_string observation.name) with
        | Current -> {state = verdict; imports; verdict = None; changed = None}
        | File_changed -> {state = "outdated"; imports; verdict = Some verdict; changed = None}
        | Import_changed name -> {state = "outdated"; imports; verdict = Some verdict; changed = uri_of name} in
      By_uri.add (Source.uri observation.source) theory known) By_uri.empty observed

(* The open documents' theories, by name, with their URIs. *)
let opened state = List.map (fun (document : Document_engine.document) ->
    Theory_name.to_string document.name, Source.uri document.source) (Document_engine.documents state.engine)

let revision state = Option.fold ~none:0 ~some:Theory_loader.revision state.closed.authority

(* The retained theories, computed afresh only once the shared cache has
   published since, a retained outcome's file has changed, or a document has
   been opened or closed, which may be the only URI an import has. Stale
   marks whose theory has since been checked again are dropped. Unless
   [follow], what the shared cache has published since is left for a later
   report: reading its observations is the costly part, and the transport
   asks for it at its own pace ({!refresh}). *)
let library ~follow state =
  match state.reports.library with
  | Some library when (not follow || library.revision = revision state) && library.stale == state.reports.stale
                      && library.opened = opened state -> state, library
  | _ ->
      (* The revision is read first, so the observations include at least
         what it counts. *)
      let revision = revision state in
      (* Protocol summaries must not own the nominal theories whose cache
         lifetimes they describe. Keep verdicts and import names only. *)
      let observed = List.map (fun (entry : Theory_loader.observation) ->
          {name = entry.name; source = entry.source; passed = Option.is_some entry.outcome;
           imports = List.map fst entry.imports; changed = entry.changed}) (observations state) in
      let index = Hashtbl.create (max 64 (List.length observed)) in
      List.iter (fun (observation : retained_observation) ->
          Hashtbl.replace index (Theory_name.to_string observation.name) observation) observed;
      let stale = By_name.filter (fun key source -> match Hashtbl.find_opt index key with
          | Some (observation : retained_observation) -> observation.source == source
          | None -> false) state.reports.stale in
      let state = {state with reports = {state.reports with stale}} in
      let library = {revision; stale; opened = opened state; index; theories = retained_theories state index observed} in
      {state with reports = {state.reports with library = Some library}}, library

(* The theories whose state an open document decides, by URI: its own
   status; a theory whose failure it reports, which has failed; and a
   document held without being checked, which has failed. *)
let documented state library =
  let documents = Document_engine.documents state.engine in
  let uri_of = uri_of state library.index in
  let imports dependencies = List.filter_map (fun (name, _) -> uri_of name) dependencies in
  let settled state imports = {state; imports; verdict = None; changed = None} in
  let is_open uri = List.exists (fun (document : Document_engine.document) -> Source.uri document.source = uri) documents
                    || By_uri.mem uri state.views.held in
  let find uri known = match By_uri.find_opt uri known with
    | Some theory -> Some theory
    | None -> By_uri.find_opt uri library.theories in
  let known = List.fold_left (fun known (document : Document_engine.document) ->
      match Document_engine.status_failure document.status with
      | Some {diagnostic; _} when diagnostic.primary.source != document.source
                                    && not (is_open (Source.uri diagnostic.primary.source)) ->
          let uri = Source.uri diagnostic.primary.source in
          let imports = Option.fold ~none:[] ~some:(fun (theory : theory) -> theory.imports) (find uri known) in
          By_uri.add uri (settled "failed" imports) known
      | _ -> known) By_uri.empty documents in
  let known = List.fold_left (fun known (document : Document_engine.document) ->
      let uri = Source.uri document.source in
      let imports = match Document_engine.status_entry document.status with
        | Some entry -> imports entry.dependencies
        | None -> Option.fold ~none:[] ~some:(fun (theory : theory) -> theory.imports) (find uri known) in
      By_uri.add uri (settled (document_state state document) imports) known) known documents in
  let known = By_uri.fold (fun uri _ known -> By_uri.add uri (settled "failed" []) known) state.views.held known in
  (* A closed theory asked to be checked waits, and then is checked, unless
     it has since been opened. *)
  let closed state known {uri; _} =
    if By_uri.mem uri known then known
    else By_uri.add uri (settled state (Option.fold ~none:[] ~some:(fun (theory : theory) -> theory.imports) (find uri known))) known in
  let known = List.fold_left (closed "pending") known (queued_requests state.closed.queued) in
  if state.closed.withdrawn then known else List.fold_left (closed "checking") known state.closed.background

(* The [graded/theories] notifications carrying these changes, as (URI,
   state now, JSON) triples, with the changes they carry. A notification
   too large to send is split; a theory too large to describe alone within
   the protocol's limits is left out, unreported, and said in a log. *)
let theories_notifications generation changes =
  let notification changes = Lsp_json.notification "graded/theories" (Object [
      "generation", integer generation; "theories", Array (List.map (fun (_, _, json) -> json) changes)]) in
  let rec split changes =
    if changes = [] then [], []
    else
      let message = notification changes in
      match Graded_wire.Limits.encode Graded_wire.Limits.editor message with
      | _ -> [message], changes
      | exception Graded_wire.Json.Unencodable reason ->
          match changes with
          | [(uri, _, _)] ->
              [Lsp_json.log Lsp_json.Warning (Lsp_json.sentence
                   (Printf.sprintf "The state of %s could not be reported: %s" (Workspace.display uri) reason))], []
          | _ ->
              let half = List.length changes / 2 in
              let first = List.take half changes and second = List.drop half changes in
              let first_messages, first_sent = split first and second_messages, second_sent = split second in
              first_messages @ second_messages, first_sent @ second_sent in
  split changes

(* A [graded/theories] notification of every theory whose state changed since
   the last one; a theory the server no longer knows is [unchecked]. While the
   retained theories are unchanged, only the theories open documents decide,
   now or at the last report, can have changed, so only they are compared.
   A theory counts as reported only once a notification that can be sent
   carries it. *)
let report_theories ?(follow = true) (state, messages) =
  if state.lifecycle <> Running then state, messages
  else
    let previous = state.reports.library in
    let state, library = library ~follow state in
    let documented = documented state library in
    let json uri theory = Object (["uri", String uri; "state", String theory.state;
                                   "imports", Array (List.map (fun uri -> String uri) theory.imports)]
                                  @ Option.fold ~none:[] ~some:(fun verdict -> ["verdict", String verdict]) theory.verdict
                                  @ Option.fold ~none:[] ~some:(fun uri -> ["changed", String uri]) theory.changed) in
    let compare uri before after = match before, after with
      | _, Some after when before <> Some after -> Some (json uri after)
      | Some _, None -> Some (json uri {state = "unchecked"; imports = []; verdict = None; changed = None})
      | _ -> None in
    let change uri after changes = match compare uri (By_uri.find_opt uri state.reports.reported) after with
      | None -> changes
      | Some json -> (uri, after, json) :: changes in
    let candidates = match previous with
      | Some previous when previous == library ->
          By_uri.fold (fun uri _ uris -> Uris.add uri uris) documented state.reports.documented
      | _ ->
          let uris known = By_uri.fold (fun uri _ uris -> Uris.add uri uris) known in
          uris state.reports.reported (uris documented (uris library.theories Uris.empty)) in
    let changes = Uris.fold (fun uri changes ->
        change uri (match By_uri.find_opt uri documented with
            | Some theory -> Some theory
            | None -> By_uri.find_opt uri library.theories) changes) candidates [] in
    let notifications, sent = theories_notifications state.generation (List.rev changes) in
    let reported = List.fold_left (fun reported (uri, after, _) -> match after with
        | Some theory -> By_uri.add uri theory reported
        | None -> By_uri.remove uri reported) state.reports.reported sent in
    {state with reports = {state.reports with reported; documented = By_uri.fold (fun uri _ uris -> Uris.add uri uris) documented Uris.empty}},
    messages @ notifications

(* The names of the theories a source imports. *)
let header source =
  List.fold_left (fun names (name, _) -> Uris.add (Theory_name.to_string name) names) Uris.empty (Import_failure.imports source)

let features state source =
  match Hashtbl.find_opt state.views.features (Source.uri source) with
  | Some features when Document_text.source features.text == source -> features
  | _ ->
      let text = Document_text.make source in
      let features = {text; folding = lazy (Source_features.folding text); header = lazy (header source)} in
      Hashtbl.replace state.views.features (Source.uri source) features;
      features

let text state source = (features state source).text

let folding state source = Lazy.force (features state source).folding

let held_diagnostic ~code source explanation =
  let first_line = String.length (Source.line source 0) in
  Diagnostic.error ~code ~phase:Diagnostic.Declaration (Source.range source 0 first_line) explanation

let publish_held state (held : held) =
  [diagnostics held.source [Lsp_json.diagnostic ~related:state.client.related held.diagnostic];
   status_of ~reason:("held", held.diagnostic) held.source state.generation "failed";
   progress_of held.source state.generation [Source.whole held.source, "failed"]]

(* A held document answers without a checked view and without reading the
   request's parameters: proof queries report its explanation, and syntax-only
   features describe its text when the server knows it. *)
let held_answer : type parameters reply. t -> held -> (parameters, reply) Lsp_request.t -> reply =
  fun state held request ->
  let source = held.source and diagnostic = held.diagnostic in
  match request with
  | Lsp_request.Goals ->
      Object ["uri", String (Source.uri source); "version", integer (Source.version source);
              "generation", integer state.generation; "state", String "failed";
              "diagnostic", Lsp_json.diagnostic ~related:true diagnostic; "message", String (Lsp_json.sentence diagnostic.message);
              "goals", Array []; "observations", Array []]
  | Lsp_request.Hover -> None
  | Lsp_request.Definition -> []
  | Lsp_request.References -> []
  | Lsp_request.DocumentHighlight -> []
  | Lsp_request.DocumentSymbols -> []
  | Lsp_request.CodeAction -> Array []
  | Lsp_request.Completion -> {Query_result.incomplete = false; items = []}
  | Lsp_request.FoldingRange -> if held.synced then folding state source else Array []
  | Lsp_request.SemanticTokens ->
      if held.synced then Source_features.semantic_tokens (text state source) else Object ["data", Array []]
  | Lsp_request.ResolveCompletion | Lsp_request.WorkspaceSymbols | Lsp_request.Syntax | Lsp_request.EntityDefinition
  | Lsp_request.PrepareRename | Lsp_request.Rename | Lsp_request.EntityDocumentation | Lsp_request.Search | Lsp_request.Checking | Lsp_request.Check
  | Lsp_request.CheckCancel -> raise (Request_error (-32602, diagnostic.message))

let held_document state params =
  (* A request without a text document item names none. *)
  match[@warning "-4"] member_opt "textDocument" params with
  | Some (Object _ as item) ->
      (match member_opt "uri" item with
       | Some (String uri) -> By_uri.find_opt uri state.views.held
       | _ -> None)
  | _ -> None

let document state uri =
  match Document_engine.find state.engine (state.name_of_uri uri) with
  | Some document when Source.uri document.source = uri -> document
  | _ -> raise (Request_error (-32602, "This document is not open."))

let text_document params = member "textDocument" params

let uri params = field "textDocument" (field "uri" as_string) params

let change json =
  let text = member "text" json |> as_string in
  match member_opt "range" json with
  | None -> Source.Replace_all text
  | Some range -> Replace {start = Lsp_json.read_position (member "start" range);
                          stop = Lsp_json.read_position (member "end" range); text}

let current_view (document : Document_engine.document) = match document.status with
  | Checked entry -> Some (Queries.checked entry)
  | Failed {prefix = Some prefix; _} -> Some (Queries.prefix prefix)
  | Failed {prefix = None; _} | Pending | Checking -> None

(* Only interactive lookups, outlines and highlighting accept a view checked
   against an older text of the document ([recent]), locating what it says in
   the current text; proof tools need the current one. *)
let query_view ?(recent = false) state uri =
  let document = document state uri in
  match current_view document, By_uri.find_opt uri state.views.last_checked with
  | Some view, _ -> document, view
  | None, Some view when recent -> document, view
  | None, _ -> raise (Request_error (-32801, "This version of the document has not been checked yet."))

(* A declaration a client names by kind and canonical name. *)
let entity kind name : Documentation.entity =
  match Documentation.kind_of_name kind, (try Some (Ident.of_string name) with Refusal.Refused _ -> None) with
  | Some kind, Some name -> {kind; name}
  | _ -> raise (Request_error (-32602, "Expected a declaration kind and a canonical name."))

(* The request's UTF-16 [position] as a byte cursor in the document's source. *)
let cursor state (document : Document_engine.document) position =
  Queries.cursor (text state document.source) position

let at state (location : Lsp_request.position) query =
  let document, entry = query_view ~recent:true state location.uri in
  query entry (cursor state document location.position)

(* A replay checks one proof again, which its check did within a theory's
   default allowance, so the same allowance shows every such proof. *)
let replay_steps = Search_control.default.max_steps

(* Answer a request under its control over the proof replays its queries
   run on the protocol loop ({!Theory_document.snapshots}): at most
   [replay_steps] steps, stopped once the client cancels the request, which
   is then answered as cancelled. Cancellation is read at most every 50 ms,
   since reading it polls the input. *)
let replaying cancelled answer =
  let read = ref (Unix.gettimeofday ()) and known = ref false in
  let stopped () =
    !known || (let now = Unix.gettimeofday () in
               now -. !read >= 0.05 && (read := now; known := cancelled (); !known)) in
  try answer (Search_control.start {Search_control.default with max_steps = replay_steps; cancelled = stopped})
  with Control_exception.Cancelled when !known -> raise (Request_error (-32800, "The request was cancelled."))

let nested_bool path json =
  try
    let value = List.fold_left (fun value field -> member field value) json path in
    value = Bool true
  with Graded_wire.Json.Schema _ -> false

let initialize state params =
  if state.lifecycle <> Starting then raise (Request_error (-32600, "The server is already initialised."));
  let related = nested_bool ["capabilities"; "textDocument"; "publishDiagnostics"; "relatedInformation"] params in
  let result = Object [
      "capabilities", Object [
        "positionEncoding", String "utf-16";
        "textDocumentSync", Object ["openClose", Bool true; "change", integer 2];
        "hoverProvider", Bool true; "definitionProvider", Bool true;
        "referencesProvider", Bool true; "documentHighlightProvider", Bool true;
        "renameProvider", Object ["prepareProvider", Bool true];
        "documentSymbolProvider", Bool true; "workspaceSymbolProvider", Bool true;
        "foldingRangeProvider", Bool true;
        "semanticTokensProvider", Object ["legend", Source_features.legend; "full", Bool true];
        "codeActionProvider", Object ["codeActionKinds", Array [String "quickfix"; String "source.fixAll"]];
        "completionProvider", Object ["resolveProvider", Bool true; "triggerCharacters", Array [String "."]];
        "experimental", Object ["gradedProofProtocol", integer 13]];
      "serverInfo", Object ["name", String "graded"]] in
  {state with lifecycle = Running; client = {state.client with related; semantic_refresh = nested_bool ["capabilities"; "workspace"; "semanticTokens"; "refreshSupport"] params}}, result

(* The diagnostic published for a document, with the diagnostic it came
   from: an import failure is published at the import clause. *)
let published state (document : Document_engine.document) = match document.status with
  | Failed {diagnostic; _} when diagnostic.primary.source == document.source -> Some (diagnostic, diagnostic)
  | Failed {diagnostic; _} ->
      (match By_uri.find_opt (Source.uri document.source) state.views.imported with
       | Some (source, anchored) when source == document.source -> Some (anchored, diagnostic)
       | _ -> None)
  | Pending | Checking | Checked _ -> None

(* The current checked view of the open document whose snapshot is [source]. *)
let view_of state source = List.find_map (fun (document : Document_engine.document) ->
    if document.source == source then current_view document else None) (Document_engine.documents state.engine)

(* The workspace edit applying [suggestions]: each edit addresses the
   source it lies in, which for an import failure is the imported theory,
   and an open document's edit names the editor's version of its text. *)
let suggestion_edit state suggestions =
  let versioned source =
    match List.find_opt (fun (open_document : Document_engine.document) -> open_document.source == source)
            (Document_engine.documents state.engine) with
    | Some open_document -> integer (Source.version open_document.buffer)
    | None -> Null in
  let edits = List.concat_map (fun (suggestion : Diagnostic.suggestion) -> suggestion.edits) suggestions in
  let sources = List.sort_uniq Source.compare_range (List.map (fun (edit : Diagnostic.edit) ->
      Source.whole edit.range.source) edits) |> List.map (fun (whole : Source.range) -> whole.source) in
  let changes = List.map (fun source -> Object [
      "textDocument", Object ["uri", String (Source.uri source); "version", versioned source];
      "edits", Array (List.filter_map (fun (edit : Diagnostic.edit) ->
          if edit.range.source == source then
            Some (Object ["range", Lsp_json.range edit.range; "newText", String edit.replacement])
          else None) edits)]) sources in
  Object ["documentChanges", Array changes]

(* Whether a client asking only for the kinds [only] (all, if absent) wants
   an action of [kind]: a requested kind covers the kinds beneath it. *)
let wants_kind params kind =
  match[@warning "-4"] member_opt "context" params with
  | Some context ->
      (match[@warning "-4"] member_opt "only" context with
       | Some (Array only) ->
           List.exists (function[@warning "-4"]
             | String wanted -> kind = wanted || String.starts_with ~prefix:(wanted ^ ".") kind
             | _ -> false) only
       | _ -> true)
  | None -> true

(* The single action applying the first suggestion of every warning and hint
   of the open document's checked view, which is every fix that edits only
   this document. A fix whose edits overlap those already chosen is left
   out, so that the action never yields an ambiguous edit; the rest are
   offered individually as quick fixes. *)
let fix_all ~control state (document : Document_engine.document) view =
  let in_document (suggestion : Diagnostic.suggestion) =
    suggestion.edits <> [] && List.for_all (fun (edit : Diagnostic.edit) -> edit.range.source == document.source) suggestion.edits in
  let first_fix (warning : Diagnostic.t) =
    if warning.primary.source != document.source then None
    else match Quick_fixes.suggestions ~control (Some view) warning with
      | suggestion :: _ when in_document suggestion -> Some (warning, suggestion)
      | _ -> None in
  let touches (a : Diagnostic.edit) (b : Diagnostic.edit) =
    if a.range.start = a.range.stop || b.range.start = b.range.stop
    then a.range.start <= b.range.stop && b.range.start <= a.range.stop
    else a.range.start < b.range.stop && b.range.start < a.range.stop in
  let compatible chosen ((_, (suggestion : Diagnostic.suggestion)) : Diagnostic.t * Diagnostic.suggestion) =
    not (List.exists (fun ((_, earlier) : Diagnostic.t * Diagnostic.suggestion) ->
        List.exists (fun edit -> List.exists (touches edit) earlier.edits) suggestion.edits) chosen) in
  let chosen = List.fold_left (fun chosen fix -> if compatible chosen fix then fix :: chosen else chosen) []
      (List.filter_map first_fix (Queries.warnings view)) in
  if chosen = [] then []
  else
    [Object ["title", String "Apply all fixes in this file"; "kind", String "source.fixAll";
             "diagnostics", Array (List.rev_map (fun ((warning : Diagnostic.t), _) ->
                 Lsp_json.diagnostic ~related:state.client.related warning) chosen);
             "edit", suggestion_edit state (List.rev_map snd chosen)]]

(* The code actions of a document: the quick fixes of the diagnostics a range
   of it meets, namely its failure, as published, and the warnings and hints
   of its checked view, among them those whose suggestions remove redundant
   parentheses or lower a grade bound, and those resembling a known name; and
   the source action that applies every such warning's and hint's fix at once. *)
let code_actions ~control state params =
  let document = document state (uri params) in
  let range = member "range" params in
  let offset field = Source.offset document.source (Lsp_json.read_position (member field range)) in
  let first = offset "start" and last = offset "end" in
  let meets (shown : Diagnostic.t) = shown.primary.start <= last && first <= shown.primary.stop in
  let failure = match published state document with
    | Some (shown, original) when meets shown -> [shown, original]
    | Some _ | None -> [] in
  let warnings = match current_view document with
    | Some view -> List.filter_map (fun (warning : Diagnostic.t) ->
        if warning.primary.source == document.source && meets warning then Some (warning, warning) else None)
        (Queries.warnings view)
    | None -> [] in
  let quick_fixes = if not (wants_kind params "quickfix") then [] else
      List.concat_map (fun ((shown : Diagnostic.t), (original : Diagnostic.t)) ->
          let json = Lsp_json.diagnostic ~related:state.client.related shown in
          Quick_fixes.suggestions ~control (view_of state original.primary.source) original
          |> List.mapi (fun index (suggestion : Diagnostic.suggestion) ->
              Object ["title", String suggestion.title; "kind", String "quickfix"; "diagnostics", Array [json];
                      "isPreferred", Bool (index = 0); "edit", suggestion_edit state [suggestion]]))
          (failure @ warnings) in
  let source_fixes = match current_view document with
    | Some view when wants_kind params "source.fixAll" -> fix_all ~control state document view
    | Some _ | None -> [] in
  Array (quick_fixes @ source_fixes)

(* The declaration under the cursor in each open document that has been
   checked, with the document's sites naming it. *)
let references state ({location; include_declaration} : Lsp_request.references) =
  let document, view = query_view ~recent:true state location.uri in
  match References.target view (cursor state document location.position) with
  | None -> []
  | Some entity ->
      let sites = List.concat_map (fun (other : Document_engine.document) ->
          match query_view ~recent:true state (Source.uri other.source) with
          | _, view -> References.sites view other.source entity
          | exception Request_error _ -> []) (Document_engine.documents state.engine) in
      let used = List.filter_map (fun (site : References.site) ->
          if site.introduces && not include_declaration then None else Some site.range) sites in
      if include_declaration && not (List.exists (fun (site : References.site) -> site.introduces) sites)
      then References.definition view entity @ used else used

(* A rename the client cannot be given: the request is well formed, so the
   protocol's code for one that failed carries the reason to its user. *)
let rename_failed message = raise (Request_error (-32803, message))

(* A rename reads every theory that could name the declaration: an open one
   from its check, which must be of its current text, and a closed one's
   file, which only shows whether it might. *)
let rename ~cancelled state ({location; new_name} : Lsp_request.rename) =
  let document, view = query_view state location.uri in
  let entity = match References.renamed_at {source = document.source; view} (cursor state document location.position) with
    | Ok (entity, _) -> entity
    | Error message -> rename_failed message in
  let documents = Document_engine.documents state.engine in
  let checked (other : Document_engine.document) = match other.status with
    | Checked _ -> Option.map (fun view -> {References.source = other.source; view}) (current_view other)
    | Failed _ | Pending | Checking -> None in
  let declares other = Option.fold ~none:false ~some:(fun document -> References.declares document entity) (checked other) in
  match List.find_opt declares documents with
  | None -> rename_failed (Printf.sprintf "Open the theory that declares %s, and wait for its check, to rename it." (Ident.to_string entity.name))
  | Some declaring ->
      let poll () = if cancelled () then raise (Request_error (-32800, "The request was cancelled.")) in
      let affected = declaring.name :: state.closed.dependants ~poll declaring.name |> List.sort_uniq Theory_name.compare in
      let names = Uris.of_list (List.map Theory_name.to_string affected) in
      (* A buffer may import what its file does not yet. *)
      let opened = List.filter (fun (other : Document_engine.document) ->
          Uris.mem (Theory_name.to_string other.name) names || Theory_name.equal other.name document.name
          || not (Uris.disjoint (Lazy.force (features state other.source).header) names)) documents in
      let ready = List.map (fun (other : Document_engine.document) -> match checked other with
          | Some ready -> ready
          | None -> rename_failed (Printf.sprintf "%s may name %s but has not been checked without errors, so it cannot be renamed yet."
                                     (Theory_name.to_string other.name) (Ident.to_string entity.name))) opened in
      let closed = List.filter_map (fun name ->
          if Option.is_some (Document_engine.find state.engine name) then None
          else (
            poll ();
            match state.closed.read with
            | None -> None
            | Some read -> match read name with
              | Ok source -> Some (name, source)
              | Error message -> rename_failed (Printf.sprintf "%s may name %s but cannot be read: %s"
                                                  (Theory_name.to_string name) (Ident.to_string entity.name) message))) affected in
      match References.rename ~documents:ready ~closed entity new_name with
      | Ok edits -> suggestion_edit state [{title = "Rename"; edits}]
      | Error message -> rename_failed message

let answer : type parameters reply.
  cancelled:(unit -> bool) -> t -> (parameters, reply) Lsp_request.t -> parameters -> t * reply =
  fun ~cancelled state request parameters ->
  match request with
  | Lsp_request.Hover -> state, replaying cancelled (fun control -> at state parameters (Queries.hover ~control))
  | Lsp_request.Definition -> state, replaying cancelled (fun control -> at state parameters (Queries.definition ~control))
  | Lsp_request.References -> state, references state parameters
  | Lsp_request.DocumentHighlight ->
      let document, view = query_view ~recent:true state parameters.uri in
      state, Option.fold ~none:[] ~some:(References.sites view document.source)
        (References.target view (cursor state document parameters.position))
  | Lsp_request.PrepareRename ->
      let document, view = query_view state parameters.uri in
      (match References.renamed_at {source = document.source; view} (cursor state document parameters.position) with
       | Ok (_, range) -> state, (range, Source.slice range)
       | Error message -> rename_failed message)
  | Lsp_request.Rename -> state, rename ~cancelled state parameters
  | Lsp_request.Completion -> state, replaying cancelled (fun control -> at state parameters (Queries.completion ~control))
  | Lsp_request.DocumentSymbols ->
      let document, entry = query_view ~recent:true state parameters in
      state, Queries.symbols entry document.source
  | Lsp_request.WorkspaceSymbols ->
      state, Queries.workspace_symbols (List.filter_map current_view (Document_engine.documents state.engine)) parameters
  | Lsp_request.FoldingRange -> state, folding state (document state parameters).source
  | Lsp_request.SemanticTokens ->
      let doc = document state parameters in
      let recent = match current_view doc with
        | Some view -> Some view
        | None -> By_uri.find_opt parameters state.views.last_checked in
      let classify = Option.map (fun view -> Queries.classify view doc.source) recent in
      state, Source_features.semantic_tokens ?classify (text state doc.source)
  | Lsp_request.CodeAction -> state, replaying cancelled (fun control -> code_actions ~control state parameters)
  | Lsp_request.Syntax -> state, replaying cancelled (fun control -> at state parameters (Queries.syntax ~control))
  | Lsp_request.EntityDefinition ->
      let _, entry = query_view state parameters.uri in
      state, Queries.entity_definition entry (entity parameters.kind parameters.name)
  | Lsp_request.EntityDocumentation ->
      let _, entry = query_view ~recent:true state parameters.uri in
      let markdown = try Queries.entity_markdown ~cancelled entry (entity parameters.kind parameters.name)
        with Control_exception.Cancelled -> raise (Request_error (-32800, "The request was cancelled.")) in
      state, markdown
  | Lsp_request.ResolveCompletion ->
      (match member_opt "data" parameters with
       | None -> state, parameters
       | Some data ->
           let uri = as_string (member "uri" data) in
           let _, entry = query_view ~recent:true state uri in
           let documentation = Queries.documentation entry (entity (as_string (member "kind" data)) (as_string (member "name" data))) in
           state, match documentation with
             | None -> parameters
             | Some _ -> Object (("documentation", Query_result.documentation_json documentation)
                                 :: List.remove_assoc "documentation" (as_object parameters)))
  | Lsp_request.Search ->
      let document, entry = query_view state parameters.location.uri in
      if parameters.generation <> state.generation || parameters.version <> Source.version document.buffer then
        raise (Request_error (-32801, "The proof changed. Refresh the proof state and try again."));
      let at = cursor state document parameters.location.position in
      let result = try replaying cancelled (fun control ->
          Proof_tools.search ~control ~cancelled ~work:state.search.search_work state.search.renderings entry at parameters.arguments)
        with
        | Proof_tools.Cancelled -> raise (Request_error (-32800, "The search was cancelled."))
        | Diagnostic.Rejected diagnostic ->
            (* The search refuses only its pattern so; its message ends with how to write one. *)
            let message = as_string (member "message" (Lsp_json.diagnostic ~related:false diagnostic)) in
            raise (Request_error (-32602, "The conclusion pattern could not be read: " ^ message)) in
      state, Object (("generation", integer state.generation) :: ("version", integer (Source.version document.buffer)) :: as_object result)
  | Lsp_request.Checking ->
      let doc = document state parameters.uri in
      let key = Source.uri doc.source in
      (* Pausing only stops scheduling: the last published diagnostics and
         proof observations remain valid for the unchanged source. *)
      let state = match parameters.action with
        | Lsp_request.Pause -> {state with paused = Uris.add key state.paused}
        | Lsp_request.Resume | Lsp_request.Recheck ->
            forget_invalidated ~own:key state.engine
              {state with paused = Uris.remove key state.paused; generation = state.generation + 1;
                          engine = Document_engine.invalidate state.engine doc.name} in
      state, ()
  | Lsp_request.Check ->
      let read = match state.closed.authority, state.closed.read with
        | Some _, Some read -> read
        | _ -> raise (Request_error (-32601, "This server keeps no shared cache, so it cannot check closed theories.")) in
      let ask (state, refused) written =
        let refuse message = state, (written, message) :: refused in
        match Theory_name.of_string written with
        | exception Refusal.Refused _ -> refuse "Expected a theory name."
        | name ->
            let waiting = is_queued state.closed.queued name
                          || (not state.closed.withdrawn && List.exists (fun {theory; _} ->
                              Theory_name.to_string theory = Theory_name.to_string name) state.closed.background) in
            (* An open document is checked anyway, as its text stands. *)
            if waiting || Option.is_some (Document_engine.find state.engine name) then state, refused
            else (match read name with
                | Ok source ->
                    {state with closed = {state.closed with queued = enqueue state.closed.queued {theory = name; uri = Source.uri source; alone = false}; asked = state.closed.asked + 1}},
                    refused
                | Error message -> refuse (Printf.sprintf "The theory %s cannot be read: %s" written (Lsp_json.sentence message))) in
      let state, refused = List.fold_left ask (state, []) parameters in
      state, List.rev refused
  | Lsp_request.CheckCancel ->
      (* What the cancelled theories were before they were asked for is
         their state again; theories their checks finished keep what they
         reached. *)
      {state with closed = {state.closed with queued = empty_queue; withdrawn = state.closed.background <> []; asked = 0; finished = 0}}, ()
  | Lsp_request.Goals ->
      let document = document state parameters.location.uri in
      let at = cursor state document parameters.location.position in
      let observation = parameters.observation in
      Option.iter (fun generation ->
          if generation <> state.generation then raise (Request_error (-32801, "This proof observation is out of date. Refresh the proof state.")))
        parameters.expected_generation;
      let fields = ["uri", String (Source.uri document.buffer); "version", integer (Source.version document.buffer);
                    "generation", integer state.generation] in
      replaying cancelled @@ fun control ->
      let data = match document.status with
        | Checked entry ->
            ("state", String "checked") :: as_object (Query_result.proof_state_json (Queries.goals ~control ?observation (Queries.checked entry) at))
        | Failed {diagnostic; prefix} when diagnostic.primary.source == document.source ->
            let data = match prefix with
              | Some prefix ->
                  let data = as_object (Query_result.proof_state_json (Queries.goals ~control ?observation (Queries.prefix prefix) at)) in
                  if at.offset < prefix.failed_command.start then
                    ("message", String "This part of the theory checked; a later command failed.") :: List.remove_assoc "message" data
                  else data
              | None -> ["goals", Array []; "observations", Array []] in
            ["state", String "failed"; "diagnostic", Lsp_json.diagnostic ~related:true diagnostic] @ data
        | Failed _ when (match By_uri.find_opt (Source.uri document.source) state.views.imported with
            | Some (source, _) -> source == document.source | None -> false) ->
            let _, diagnostic = By_uri.find (Source.uri document.source) state.views.imported in
            ["state", String "failed"; "diagnostic", Lsp_json.diagnostic ~related:true diagnostic;
             "message", String (Lsp_json.sentence diagnostic.message); "goals", Array []; "observations", Array []]
        | Checking when Option.is_some (crash state document) ->
            ["state", String "failed"; "diagnostic", Lsp_json.diagnostic ~related:true (Option.get (crash state document));
             "goals", Array []; "observations", Array []]
        | (Pending | Checking | Failed _) as status ->
            let name = if Uris.mem (Source.uri document.source) state.paused then "paused" else
              match status with Failed _ -> "failed" | Checking -> "checking" | Pending | Checked _ -> "pending" in
            ["state", String name; "goals", Array []; "observations", Array []] in
      {state with active = (if parameters.background then state.active else Some (Source.uri document.source))}, Object (fields @ data)

let request ~cancelled state method_ params =
  match method_ with
  | "initialize" -> initialize state params
  | _ when state.lifecycle = Starting -> raise (Request_error (-32002, "The server is not initialised yet."))
  | _ when stopping state -> raise (Request_error (-32600, "The server has shut down."))
  | "shutdown" -> {state with lifecycle = Shutdown}, Null
  | _ ->
      match held_document state params, Lsp_request.of_method method_ with
      | Some held, Some (Request request) -> state, Lsp_request.encode request (held_answer state held request)
      | Some held, None -> raise (Request_error (-32602, held.diagnostic.message))
      | None, Some (Request request) ->
          let state, reply = answer ~cancelled state request (Lsp_request.decode request params) in
          state, Lsp_request.encode request reply
      | None, None -> raise (Request_error (-32601, "The server does not support " ^ method_ ^ "."))

let limit = Document_engine.default_limits.max_document_bytes

(* A rejection's reason as a fragment inside a sentence of our own. *)
let reason text =
  let text = Lsp_json.sentence text in
  let text = if String.ends_with ~suffix:"." text then String.sub text 0 (String.length text - 1) else text in
  String.uncapitalize_ascii text

let engine_document state uri = List.find_opt (fun (document : Document_engine.document) ->
    Source.uri document.source = uri) (Document_engine.documents state.engine)

(* Stop checking an open document; its dependants read the disk instead. *)
let release state uri =
  match engine_document state uri with
  | None -> state
  | Some document ->
      forget_invalidated ~own:uri state.engine
        {state with engine = Document_engine.close state.engine document.name; generation = state.generation + 1; views = {state.views with last_checked = By_uri.remove uri state.views.last_checked; crashed = By_uri.remove uri state.views.crashed; imported = By_uri.remove uri state.views.imported}; files = {state.files with disk = By_uri.remove uri state.files.disk}}

let hold state ~code ?(synced = true) source explanation =
  let uri = Source.uri source in
  let released = Option.is_some (engine_document state uri) in
  let state = release state uri in
  let held = {source; diagnostic = held_diagnostic ~code source explanation; synced} in
  let state = {state with views = {state.views with held = By_uri.add uri held state.views.held}} in
  state, (if released then invalidated state else []) @ publish_held state held

let megabytes bytes = Printf.sprintf "%.1f MiB" (float_of_int bytes /. 1048576.)

(* The file of an open document as last read, read now if it has not been
   since the document was opened or the file last changed. Only a file of
   the document's own URI can stand for it. *)
let disk_of state uri name = match By_uri.find_opt uri state.files.disk with
  | Some disk -> state, disk
  | None ->
      let disk = match state.closed.read with
        | Some read -> (match read name with Ok disk when Source.uri disk = uri -> Some disk | Ok _ | Error _ -> None)
        | None -> None in
      {state with files = {state.files with disk = By_uri.add uri disk state.files.disk}}, disk

(* A buffer with its file's very text checks the file's own source, which
   other loads, such as research, read too, so that one check serves both. *)
let basis disk source = match disk with
  | Some disk when String.equal (Source.text disk) (Source.text source) -> Some disk
  | Some _ | None -> None

(* Check this text of an open document if the server can; otherwise hold it
   with the reason it is not checked. A held document is admitted again by
   any change that removes the reason. *)
let admit state source =
  let uri = Source.uri source in
  match state.name_of_uri uri with
  | exception Invalid_argument explanation -> hold state ~code:Diagnostic.Workspace_name source explanation
  | name ->
      let size = String.length (Source.text source) in
      if size > limit then
        hold state ~code:Diagnostic.Document_size source
          (Printf.sprintf "This document is %s, more than the %s a checked document may be, so it is not checked."
             (megabytes size) (megabytes limit))
      else match Document_engine.find state.engine name with
        | Some other when Source.uri other.source <> uri ->
            hold state ~code:Diagnostic.Workspace_name source
              (Printf.sprintf "This document is the theory %s, which is already open as %s, so it is not checked."
                 (Theory_name.to_string name) (Workspace.display (Source.uri other.source)))
        | _ ->
            let state, disk = disk_of state uri name in
            match Document_engine.update state.engine ~name ?basis:(basis disk source) source with
            | exception Invalid_argument message ->
                hold state ~code:Diagnostic.Document_open source ("This document is not checked: " ^ reason message ^ ".")
            | engine ->
                let state = forget_invalidated ~own:uri state.engine
                    {state with engine; generation = state.generation + 1; views = {state.views with held = By_uri.remove uri state.views.held}} in
                state, invalidated state

(* The text after a change. A document whose text the server lost can only
   resume from a full-text change; until then its edits are ignored. *)
let changed ~synced source ~version changes =
  let rec from_full_text latest = function
    | [] -> latest
    | (Source.Replace_all _ :: rest) as all -> from_full_text (Some all) rest
    | Source.Replace _ :: rest -> from_full_text latest rest in
  let changes = if synced then Some changes else from_full_text None changes in
  Option.map (Source.change source ~version) changes

let notify state method_ params =
  match method_ with
  | "exit" -> {state with lifecycle = Exited (if state.lifecycle = Shutdown then 0 else 1)}, []
  | _ when state.lifecycle = Starting || stopping state -> state, []
  | "textDocument/didOpen" ->
      let item = text_document params in
      let uri = member "uri" item |> as_string in
      let version = member "version" item |> as_integer in
      if By_uri.mem uri state.views.held || Option.is_some (engine_document state uri) then
        invalid_arg "This document is already open.";
      (match Source.make ~uri ~version (member "text" item |> as_string) with
       | source -> admit state source
       | exception Refusal.Refused message ->
           hold state ~code:Diagnostic.Document_encoding ~synced:false (Source.make ~uri ~version "")
             ("This document's text cannot be read (" ^ reason message ^ "), so it is not checked. \
               Reopen it once it is valid UTF-8."))
  | "$/cancelRequest" -> state, []
  | "textDocument/didChange" ->
      let uri = uri params in
      let current, synced = match By_uri.find_opt uri state.views.held with
        | Some held -> held.source, held.synced
        | None -> (document state uri).buffer, true in
      (* A well-formed edit is always applied; one that cannot be leaves the
         server without the document's text, which it says on the document. *)
      (match
         let version = member "version" (text_document params) |> as_integer in
         changed ~synced current ~version (member "contentChanges" params |> as_array |> List.map change)
       with
       | Some source -> admit state source
       | None -> state, []
       | exception (Invalid_argument message | Refusal.Refused message | Graded_wire.Json.Schema {message; _}) ->
           hold state ~code:Diagnostic.Document_sync ~synced:false current
             ("An edit could not be applied (" ^ reason message ^ "), so the server no longer has this document's \
               text and does not check it. Close and reopen the document to check it again."))
  | "textDocument/didClose" ->
      let uri = uri params in
      Hashtbl.remove state.views.features uri;
      (match By_uri.find_opt uri state.views.held with
       | Some held ->
           {state with paused = Uris.remove uri state.paused; views = {state.views with held = By_uri.remove uri state.views.held}}, [diagnostics held.source []]
       | None ->
           let doc = document state uri in
           (* The buffer's outcome describes the file only if they agree. *)
           let state = match observation state doc.name, state.closed.read with
             | Some observed, Some read when (match read doc.name with
                 | Ok disk -> Source.text disk = Source.text observed.source
                 | Error _ -> false) -> state
             | _ -> outdate state doc.name in
           let state = {(release state uri) with paused = Uris.remove uri state.paused} in
           state, diagnostics doc.buffer [] :: invalidated state)
  | "workspace/didChangeWatchedFiles" ->
      (* An open document's buffer, not its file, is what the server checks,
         so its file only decides whether the buffer shares the file's
         source: a buffer whose text the file now has, as once saved, checks
         the file's source from then on. Files without a theory name cannot
         be imported, and change nothing. *)
      let named = member "changes" params |> as_array |> List.filter_map (fun change ->
          let uri = member "uri" change |> as_string in
          match state.name_of_uri uri with
          | name -> Some (uri, name)
          | exception Invalid_argument _ -> None) in
      let opened, closed = List.partition (fun (_, name) -> Option.is_some (Document_engine.find state.engine name)) named in
      let generation = state.generation in
      let state = List.fold_left (fun state (uri, name) ->
          let state, disk = disk_of {state with files = {state.files with disk = By_uri.remove uri state.files.disk}} uri name in
          match Document_engine.find state.engine name with
          | Some document when Source.uri document.buffer = uri ->
              (match basis disk document.buffer with
               | Some disk when disk != document.source ->
                   forget_invalidated ~own:uri state.engine
                     {state with engine = Document_engine.share state.engine ~name disk; generation = state.generation + 1}
               | Some _ | None -> state)
          | Some _ | None -> state) state opened in
      let closed = List.sort_uniq (fun a b -> String.compare (Theory_name.to_string a) (Theory_name.to_string b)) (List.map snd closed) in
      let state = if closed = [] then state else
          (* Without the files, every retained outcome among them is outdated. *)
          let state = observe_files state (Option.value state.closed.read ~default:(fun _ -> Error "")) closed in
          forget_invalidated state.engine
            {state with engine = List.fold_left Document_engine.invalidate state.engine closed; generation = state.generation + 1; files = {state.files with disk_revision = state.files.disk_revision + 1}} in
      state, if state.generation = generation then [] else invalidated state
  | _ -> state, []

(* An exception that one message's handling confines ({!Control_exception.confined})
   answers that message alone, with its JSON-RPC code and text: an exhausted
   resource stops the request, and anything else unexpected is a defect in
   the server, not in the request. The session and its other documents
   continue; cancellation and Sys.Break propagate. *)
(* A proof replay reports a budget it exhausted, or a failure it observed
   nothing of, as the diagnostic of the check it repeated. *)
let rejected error = match error with
  | Diagnostic.Rejected diagnostic -> Some diagnostic
  | _ -> None

let confined method_ error = match Control_exception.exhaustion error, rejected error with
  | Some {message; _}, _ -> -32803, Printf.sprintf "Handling %s stopped: %s." method_ message
  | None, Some diagnostic when diagnostic.exhausted ->
      -32803, Printf.sprintf "Handling %s stopped: %s" method_ diagnostic.message
  | None, Some diagnostic -> -32603, Printf.sprintf "Handling %s failed: %s" method_ diagnostic.message
  | None, None -> -32603, Printf.sprintf "Internal error while handling %s: %s." method_ (Internal_error.describe error)

let stopped error = match Control_exception.exhaustion error, rejected error with
  | Some exhaustion, _ -> Exhausted exhaustion
  | None, Some diagnostic when diagnostic.exhausted ->
      Exhausted {code = Diagnostic.code_name diagnostic.code; message = diagnostic.message; transient = false}
  | None, Some diagnostic -> Fault diagnostic.message
  | None, None -> Fault (Internal_error.describe error)

(* How far the closed theories asked for have been checked. *)
let checks state = Lsp_json.notification "graded/checks" (Object ["done", integer state.closed.finished; "total", integer state.closed.asked])

(* More closed theories asked for have been checked; once every one has,
   the count starts afresh. *)
let checked_some state count =
  if count = 0 then state, []
  else
    let state = {state with closed = {state.closed with finished = state.closed.finished + count}} in
    let message = checks state in
    (if state.closed.finished >= state.closed.asked && queued_requests state.closed.queued = [] then {state with closed = {state.closed with asked = 0; finished = 0}} else state),
    [message]

(* After [graded/checking], the documents it made pending, and the document's
   own state when pausing leaves it unfinished. *)
let checking_messages state params =
  let pending = invalidated state in
  match engine_document state (uri params) with
  | Some document when document.status = Checking && Uris.mem (Source.uri document.source) state.paused ->
      pending @ [status state document]
  | _ -> pending

let receive_message ~cancelled state message =
  let id = try member_opt "id" message with Graded_wire.Json.Schema _ -> None in
  let failure code message = match id with
    | Some id -> state, [Lsp_json.error id code (Lsp_json.sentence message)]
    | None -> state, [Lsp_json.log Lsp_json.Error (Lsp_json.sentence message)] in
  (* A message that is not an object has no envelope. *)
  let[@warning "-4"] envelope = match message with
    | Object fields -> List.assoc_opt "jsonrpc" fields = Some (String "2.0")
        && (match List.assoc_opt "method" fields with Some (String _) -> true | _ -> false)
    | _ -> false in
  (* Only an answer to a refresh is one. *)
  let[@warning "-4"] refresh_reply = match id, message with
    | Some (String id), Object fields when List.assoc_opt "jsonrpc" fields = Some (String "2.0")
        && not (List.mem_assoc "method" fields) && (List.mem_assoc "result" fields || List.mem_assoc "error" fields)
        && state.client.refresh_pending = Some id -> Some id
    | _ -> None in
  if Option.is_some refresh_reply then {state with client = {state.client with refresh_pending = None}}, []
  else if not envelope then state, [Lsp_json.error Null (-32600) "This is not a valid JSON-RPC message."]
  else try
    if member "jsonrpc" message <> String "2.0" then raise (Request_error (-32600, "Only JSON-RPC 2.0 is supported."));
    let method_ = member "method" message |> as_string in
    let params = match member_opt "params" message with Some params -> params | None -> Object [] in
    (* Only a request with an identifier gets an answer. *)
    match[@warning "-4"] id with
    | Some (String _ | Number _ as id) ->
        let state, result = request ~cancelled:(fun () -> cancelled id) state method_ params in
        state, Lsp_json.response id result :: (match method_ with
            | "graded/checking" -> checking_messages state params
            | "graded/check" | "graded/checkCancel" -> [checks state]
            | _ -> [])
    | Some _ -> state, [Lsp_json.error Null (-32600) "A request id must be a string or a number."]
    | None ->
        (try notify state method_ params with
         | Invalid_argument message | Request_error (_, message) -> failure (-32602) message
         | Graded_wire.Json.Schema {path; message} ->
             failure (-32602) ("The notification is malformed: " ^ schema_message ("params" :: path) message)
         | error when Control_exception.confined error -> let code, text = confined method_ error in failure code text)
  with
  | Request_error (code, message) -> failure code message
  | Invalid_argument message -> failure (-32602) message
  | Graded_wire.Json.Schema {path; message} -> failure (-32602) ("The request is malformed: " ^ schema_message ("params" :: path) message)
  | error when Control_exception.confined error ->
      let method_ = try member "method" message |> as_string with Graded_wire.Json.Schema _ -> "a message" in
      let code, text = confined method_ error in
      failure code text

let receive ?(cancelled = fun _ -> false) state message = report_theories ~follow:false (receive_message ~cancelled state message)

(* The requests that replay proofs or read many documents, and whose answers change nothing in the
   session but, for the proof state, the document in view. *)
let replays = ["textDocument/hover"; "textDocument/definition"; "textDocument/completion"; "textDocument/codeAction";
               "textDocument/references"; "textDocument/documentHighlight"; "textDocument/prepareRename"; "textDocument/rename";
               "graded/syntax"; "graded/search"; "graded/goals"]

let deferred state message =
  let field name = try member_opt name message with Graded_wire.Json.Schema _ -> None in
  match[@warning "-4"] field "id", field "method" with
  | Some (String _ | Number _), Some (String method_)
    when List.mem method_ replays && state.lifecycle = Running && not (stopping state) ->
      (* Asking for the proof state brings its document into view now, as
         answering it would. *)
      let state =
        if method_ <> "graded/goals" then state
        else match Lsp_request.decode Lsp_request.Goals (Option.value ~default:(Object []) (field "params")) with
          | {location; background; _} when not background ->
              (match engine_document state location.uri with
               | Some document -> {state with active = Some (Source.uri document.source)}
               | None -> state)
          | _ -> state
          | exception (Graded_wire.Json.Schema _ | Invalid_argument _ | Request_error _) -> state in
      Some (state, fun ~cancelled -> snd (receive_message ~cancelled:(fun _ -> cancelled ()) state message))
  | _ -> None

let dropped state reason =
  let explanation = "A message from the editor could not be read (" ^ reason ^ "), so the server may no longer have \
                     this document's text and does not check it. Close and reopen the document to check it again." in
  let unsync (state, messages) source =
    let state, more = hold state ~code:Diagnostic.Document_sync ~synced:false source explanation in
    state, messages @ more in
  let open_buffers = List.map (fun (document : Document_engine.document) -> document.buffer)
      (Document_engine.documents state.engine) in
  let held = By_uri.fold (fun _ (held : held) sources -> if held.synced then held.source :: sources else sources)
      state.views.held [] in
  report_theories ~follow:false (List.fold_left unsync (state, []) (open_buffers @ held))

let next_check state =
  if state.lifecycle <> Running then state, None, []
  else
    try
      let documents = Document_engine.documents state.engine |> List.sort (fun a b ->
          compare (Some (Source.uri b.Document_engine.source) = state.active)
                  (Some (Source.uri a.Document_engine.source) = state.active)) in
      match List.find_opt (fun document -> document.Document_engine.status = Pending
        && not (Uris.mem (Source.uri document.source) state.paused)) documents with
      | None -> state, None, []
      | Some document ->
          let engine, work = Document_engine.start state.engine document.name in
          let overlays = List.map (fun (open_document : Document_engine.document) -> open_document.name, open_document.source)
              (Document_engine.documents state.engine) in
          let basis = document.source in
          let demand = if Some (Source.uri document.source) = state.active then Theory_scheduler.awaited ()
            else Theory_scheduler.speculative () in
          let job = {name = document.name; source = document.buffer; basis; work; overlays;
                     header = lazy (header basis); disk_revision = state.files.disk_revision; demand} in
          let checking = Option.get (Document_engine.find engine document.name) in
          let state = {state with engine; views = {state.views with crashed = By_uri.remove (Source.uri document.source) state.views.crashed}} in
          (* Every other document still waiting now waits behind this one. *)
          let waiting = List.filter_map (fun (other : Document_engine.document) ->
              if other.status = Pending && not (Uris.mem (Source.uri other.source) state.paused) then Some (status state other)
              else None) (Document_engine.documents state.engine) in
          state, Some job, status state checking :: waiting
    with error when Control_exception.confined error -> state, None, [Lsp_json.log Lsp_json.Error (snd (confined "the next check" error))]

(* What the shared cache has published is followed by {!refresh}, which the
   server throttles; the next check reports only what the documents decide. *)
let next state =
  let state, job, messages = next_check state in
  let state, messages = report_theories ~follow:false (state, messages) in
  state, job, messages

let attend state job =
  if Some (Source.uri job.source) = state.active then Theory_scheduler.await job.demand

let preempted state job =
  match state.active with
  | Some active when active <> Source.uri job.source && not (Uris.mem active state.paused) ->
      List.exists (fun (document : Document_engine.document) ->
          Source.uri document.source = active && document.status = Pending) (Document_engine.documents state.engine)
  | Some _ | None -> false

let current state job =
  not (stopping state) && not (Uris.mem (Source.uri job.source) state.paused) &&
  match Document_engine.find state.engine job.name with
  | Some document -> document.buffer == job.source && document.status = Checking
  | None -> false

(* A check superseded only by an edit of its document's text, one that keeps
   every import the check is loading, still loads what its successor will
   import; anything else it reads, the other open documents and the files,
   must be as it captured them. *)
let relevance state job =
  if current state job then Relevant
  else match superseded state job with
    | Some document when Uris.subset (Lazy.force job.header) (Lazy.force (features state document.source).header) ->
        Imports_relevant
    | Some _ | None -> Irrelevant

let progress state job ({document; checked} : Theory_document.progress) =
  if not (current state job && same_version document.source job.basis) then []
  else [progress_of job.source state.generation (List.mapi (fun index command ->
      Theory_syntax.extent command,
      if index < checked then "checked" else if index = checked then "checking" else "pending") document.commands)]

(* A superseded check is reported before edits pause, when {!relevance}
   would read the new text's header: until the transport decides, it is
   still loading the imports. One it then cancels reports no more, and its
   outcome forgets its tally. *)
let importing state job imports =
  let document = if current state job then Document_engine.find state.engine job.name else superseded state job in
  match document with
  | Some document ->
      let state = {state with loading = Some (job, imports)} in
      state, [status state document]
  | None ->
      (match state.loading with
       | Some (loading, _) when loading == job -> {state with loading = None}
       | _ -> state), []

(* The tally of a check's imports, from its load's activity: how far
   discovery has read them, then the closure less the document itself, each
   import checked or taken from the cache, and the imports being checked, in
   the order they began, each from its check's beginning, or the wait for
   another load's check of it, to its end. A report follows each change, and
   only a change. Activity arrives from several domains at once, so each
   change is reported under the lock that orders it: reports leave in the
   order of the changes, and the latest report is the current tally. *)
let tally job report =
  let own = Theory_name.components job.name in
  let lock = Mutex.create () and loading = ref (Importing {checked = 0; total = 0; current = []}) in
  let settle change = Mutex.protect lock (fun () ->
      let after = change !loading in
      if after != !loading then (loading := after; report after)) in
  let update change = settle (function Importing imports as before ->
      let after = change imports in if after == imports then before else Importing after
    | Discovering _ as before -> before) in
  let same name other = Theory_name.components other = Theory_name.components name in
  let begun name imports =
    if List.exists (same name) imports.current then imports else {imports with current = imports.current @ [name]} in
  let ended name imports =
    if List.exists (same name) imports.current then {imports with current = List.filter (fun other -> not (same name other)) imports.current}
    else imports in
  (* Only discovery reports its own progress. *)
  fun (activity : Theory_loader.activity) -> match[@warning "-4"] activity with
    | Discovering {read; found; latest} -> settle (fun _ -> Discovering {read; found; latest})
    | Closure count -> settle (fun _ -> Importing {checked = 0; total = count - 1; current = []})
    | (Checking name | Awaiting (name, _)) when Theory_name.components name <> own -> update (begun name)
    | Finished name when Theory_name.components name <> own -> update (ended name)
    | Checked name when Theory_name.components name <> own ->
        update (fun imports -> let imports = ended name imports in {imports with checked = imports.checked + 1})
    | _ -> ()

let run ?jobs ?control ?backend ?on_progress ?on_imports ?on_imported job ~read =
  (* Expected failures and cancellation are already outcomes. A defect of the
     checker, or a resource the document exhausts, such as the stack, is
     confined to this one document. *)
  let sources = ref job.overlays in
  let read name =
    let result = read name in
    Result.iter (fun source -> sources := (name, source) :: !sources) result;
    result in
  (* Only activity on the imported theory is reported. *)
  let imported = Option.map (fun report (activity : Theory_loader.activity) -> match[@warning "-4"] activity with
      | Queued name | Checking name | Awaiting (name, _) when Theory_name.to_string name = Theory_name.to_string job.name -> report ()
      | _ -> ()) on_imported in
  let on_activity = match Option.map (tally job) on_imports, imported with
    | Some tally, Some imported -> Some (fun activity -> tally activity; imported activity)
    | Some observe, None | None, Some observe -> Some observe
    | None, None -> None in
  let result = try Ok (Document_engine.run ?jobs ?control ?backend ?on_progress ?on_activity ~demand:job.demand job.work ~read) with
    | error when Control_exception.confined error -> Error (stopped error) in
  {job; result; sources = !sources}

let failed_check job error = {job; result = Error (stopped error); sources = job.overlays}

let crashed state job reason =
  let uri = Source.uri job.source in
  let start = Source.range job.source 0 0 in
  let advice = "Other documents are unaffected; edit or recheck this document to try again." in
  let diagnostic = match reason with
    | Fault description ->
        Diagnostic.error ~code:Internal_exception ~phase:Diagnostic.Internal start
          (Printf.sprintf "Checking stopped because of an internal error: %s. %s" description advice)
    | Exhausted {code; message} ->
        Diagnostic.exhaustion ~code:(Diagnostic.code_of_name code) ~phase:Diagnostic.Internal start
          (Printf.sprintf "Checking stopped because %s. %s" message advice) in
  let state = {state with views = {state.views with crashed = By_uri.add uri (job.source, diagnostic) state.views.crashed}} in
  match Document_engine.find state.engine job.name with
  | Some document -> state, [diagnostics job.source [Lsp_json.diagnostic ~related:state.client.related diagnostic];
                             status_of ~reason:("crashed", diagnostic) document.buffer state.generation "failed";
                             progress_of document.buffer state.generation [Source.whole document.buffer, "failed"]]
  | None -> state, []

let publish state outcome result =
  let engine, accepted = Document_engine.finish state.engine result in
  let state = {state with engine} in
  if accepted <> Document_engine.Installed || stopping state then state, []
  else match Document_engine.find engine outcome.job.name with
    | None -> state, []
    | Some document ->
        let foreign = match Document_engine.status_failure document.status with
          | Some {diagnostic; _} when diagnostic.primary.source != document.source ->
              Some (Import_failure.anchor ~root:document.source ~sources:outcome.sources diagnostic)
          | _ -> None in
        let errors = match Document_engine.status_failure document.status with
          | Some {diagnostic; _} -> [Lsp_json.diagnostic ~related:state.client.related (Option.value foreign ~default:diagnostic)]
          | None -> [] in
        let warnings = match current_view document with
          | Some view -> List.map (Lsp_json.diagnostic ~related:state.client.related) (Queries.warnings view)
          | None -> [] in
        let state = match current_view document with
          | Some view -> {state with views = {state.views with last_checked = By_uri.add (Source.uri document.source) view state.views.last_checked}}
          | None -> state in
        let state = {state with views = {state.views with imported = match foreign with
          | Some diagnostic -> By_uri.add (Source.uri document.source) (document.source, diagnostic) state.views.imported
          | None -> By_uri.remove (Source.uri document.source) state.views.imported}} in
        let messages = [diagnostics document.buffer (errors @ warnings); status state document]
          @ Option.fold ~none:[] ~some:(fun commands -> [progress_of document.buffer state.generation commands]) (settled document) in
        if not state.client.semantic_refresh || Option.is_some state.client.refresh_pending then state, messages
        else
          let id = "graded/semantic-refresh/" ^ string_of_int state.client.refresh_serial in
          {state with client = {state.client with refresh_serial = state.client.refresh_serial + 1; refresh_pending = Some id}},
          messages @ [Object ["jsonrpc", String "2.0"; "id", String id;
                              "method", String "workspace/semanticTokens/refresh"]]

(* Publishing a result is guarded as a check is: a defect there fails the
   document it concerns, which an edit or recheck retries. *)
let finish_check state outcome =
  let failed reason = if current state outcome.job then crashed state outcome.job reason else state, [] in
  match outcome.result with
  | Error reason -> failed reason
  | Ok result ->
      try publish state outcome result with
      | error when Control_exception.confined error -> failed (stopped error)

let finish state outcome =
  let state = match state.loading with
    | Some (job, _) when job == outcome.job -> {state with loading = None}
    | _ -> state in
  report_theories (finish_check state outcome)

let refresh state = report_theories (state, [])

let documents state = Document_engine.documents state.engine

type background = {
  theories : request list;  (** In the order asked for. *)
  authority : Theory_loader.authority;
  overlays : (Theory_name.t * Source.t) list;  (** The open documents' checked sources, read before the disk. *)
}

(* How a background check ended: with each theory checked, or failed with
   this diagnostic; with the discovery of their imports failed for all of
   them, as for a missing or cyclic import; cancelled; or stopped by a defect
   or an exhausted resource. *)
type ended =
  | Verdicts of (Theory_name.t * Diagnostic.t option) list
  | Undiscovered of Diagnostic.t
  | Cancelled
  | Stopped of stopped

type background_outcome = { check : background; ended : ended }

(* Whether an open document waits to be checked, which comes before any
   closed theory. *)
let waiting (state : t) = List.exists (fun (document : Document_engine.document) ->
    document.status = Pending && not (Uris.mem (Source.uri document.source) state.paused))
    (Document_engine.documents state.engine)

(* How many closed theories one background check takes at most: together
   they share one discovery of their imports, while their count still moves
   as checks finish. *)
let batch = 16

let next_background (state : t) =
  match state.closed.authority with
  | Some authority when state.lifecycle = Running && state.closed.background = [] && not (waiting state) ->
      (* Theories opened since they were asked for are checked as their
         documents, and a theory to be checked alone is checked so. *)
      let rec take queue taken opened =
        match dequeue queue with
        | _ when List.length taken >= batch -> queue, taken, opened
        | None -> queue, taken, opened
        | Some (request, rest) when Option.is_some (Document_engine.find state.engine request.theory) -> take rest taken (opened + 1)
        | Some (request, rest) when request.alone -> if taken = [] then rest, [request], opened else queue, taken, opened
        | Some (request, rest) -> take rest (request :: taken) opened in
      let queued, taken, opened = take state.closed.queued [] 0 in
      let state, counted = checked_some {state with closed = {state.closed with queued}} opened in
      if taken = [] then state, None, counted
      else
        let theories = List.rev taken in
        let overlays = List.map (fun (document : Document_engine.document) -> document.name, document.source)
            (Document_engine.documents state.engine) in
        let state, messages = report_theories ({state with closed = {state.closed with background = theories}}, counted) in
        state, Some {theories; authority; overlays}, messages
  | _ -> state, None, []

let background_current (state : t) = not (stopping state) && not state.closed.withdrawn

let run_background ?jobs ?control ?backend check ~read =
  let read name =
    match List.find_opt (fun (open_name, _) -> Theory_name.to_string open_name = Theory_name.to_string name) check.overlays with
    | Some (_, source) -> Ok source
    | None -> read name in
  let roots = List.map (fun request -> request.theory) check.theories in
  let ended = match Theory_loader.shared_check ?jobs ?control ?backend ~requester:"the editor's check of closed theories"
                      ~proposals:[] check.authority ~read roots with
    | Ok results -> Verdicts (List.map (fun (name, result) -> name, match result with
        | Ok _ -> None
        | Error (diagnostic, _) -> Some diagnostic) results)
    | Error diagnostic -> Undiscovered diagnostic
    | exception Search_control.Cancelled -> Cancelled
    | exception error when Control_exception.confined error -> Stopped (stopped error) in
  {check; ended}

let failed_background check error =
  {check; ended = if error == Search_control.Cancelled then Cancelled else Stopped (stopped error)}

let finish_background (state : t) {check; ended} =
  let withdrawn = state.closed.withdrawn in
  let state = {state with closed = {state.closed with background = []; withdrawn = false}} in
  let unexplained (request : request) reason = Lsp_json.log Lsp_json.Warning
      (Lsp_json.sentence (Printf.sprintf "The theory %s could not be checked: %s" (Theory_name.to_string request.theory) reason)) in
  let everyone reason = List.map (fun request -> unexplained request reason) check.theories in
  (* A failure of a theory's own that the cache retains is its reported
     state; any other, as a failed import, is said here. *)
  let verdict (request : request) = function
    | None -> []
    | Some (diagnostic : Diagnostic.t) ->
        let retained = match observation state request.theory with
          | Some observed -> Option.is_none observed.outcome | None -> false in
        if retained then [] else [unexplained request diagnostic.message] in
  let state, messages, counted = match ended with
    | _ when withdrawn -> state, [], 0
    | Cancelled -> state, [], List.length check.theories
    | Verdicts verdicts ->
        state, List.concat_map (fun (request : request) ->
            verdict request (Option.join (List.find_map (fun (name, verdict) ->
                if Theory_name.to_string name = Theory_name.to_string request.theory then Some verdict else None) verdicts))) check.theories,
        List.length check.theories
    | Undiscovered diagnostic ->
        (* One theory's missing or cyclic import stops a check of several
           before any is checked, so each is checked again by itself, and
           counted then. *)
        (match check.theories with
         | [request] -> state, [unexplained request diagnostic.message], 1
         | requests when stopping state -> state, [], List.length requests
         | requests ->
             {state with closed = {state.closed with queued = requeue state.closed.queued (List.map (fun request -> {request with alone = true}) requests)}}, [], 0)
    | Stopped (Fault description) -> state, everyone ("an internal error stopped it: " ^ description), List.length check.theories
    | Stopped (Exhausted {message; _}) -> state, everyone message, List.length check.theories in
  let state, counted = checked_some state counted in
  report_theories (state, messages @ counted)
