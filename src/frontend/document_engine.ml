[@@@warning "+4"]

(** Logical snapshots never cross document versions by a filename-only cache.
    Opaque in-memory tickets guard asynchronous publication independently of
    the transport, editor, and choice of worker scheduling. *)
module Names = Map.Make (String)

module Dependencies = Stdlib.Set.Make (String)

type failure = { diagnostic : Diagnostic.t; prefix : Theory_document.prefix option }

type status =
  | Pending
  | Checking
  | Checked of Theory_loader.entry
  | Failed of failure

let status_entry = function
  | Checked entry -> Some entry
  | Pending | Checking | Failed _ -> None

let status_failure = function
  | Failed failure -> Some failure
  | Pending | Checking | Checked _ -> None

type document = { name : Theory_name.t; source : Source.t; buffer : Source.t; status : status }

type limits = { max_documents : int; max_document_bytes : int; max_changes : int }

let default_limits = {max_documents = 256; max_document_bytes = 8 * 1024 * 1024; max_changes = 1024}

type ticket = unit ref

type buffer = { view : document; dependencies : Dependencies.t; ticket : ticket option }

type t = {
  base : Theory_name.t;
  limits : limits;
  buffers : buffer Names.t;
  revisions : ticket Names.t;
  cache : Theory_loader.t;
  authority : Theory_loader.authority option;
}

let create ?authority ?(limits = default_limits) base =
  if limits.max_documents < 1 || limits.max_document_bytes < 1 || limits.max_changes < 1 then
    invalid_arg "document engine limits must be positive";
  {base = Theory.name base; limits; buffers = Names.empty; revisions = Names.empty;
   cache = Theory_loader.create base; authority}

let documents state = Names.bindings state.buffers |> List.map (fun (_, buffer) -> buffer.view)

let find state name = Option.map (fun buffer -> buffer.view) (Names.find_opt (Theory_name.to_string name) state.buffers)

let require state name =
  match Names.find_opt (Theory_name.to_string name) state.buffers with
  | Some buffer -> buffer
  | None -> invalid_arg ("document is not open: " ^ Theory_name.to_string name)

let discard_idle_revisions state =
  if Names.exists (fun _ buffer -> Option.is_some buffer.ticket) state.buffers then state
  else {state with revisions = Names.empty}

let invalidate state name =
  let key = Theory_name.to_string name in
  if key = Theory_name.to_string state.base then invalid_arg "cannot invalidate the built-in theory";
  let buffers = Names.mapi (fun candidate buffer ->
      if candidate = key || Dependencies.mem key buffer.dependencies then
        {buffer with view = {buffer.view with status = Pending}; ticket = None}
      else buffer) state.buffers in
  discard_idle_revisions {state with buffers; revisions = Names.add key (ref ()) state.revisions}

let check_size state source =
  if String.length (Source.text source) > state.limits.max_document_bytes then
    invalid_arg "document byte limit exceeded"

(* A basis may stand for a buffer only as the very same document text. *)
let check_basis ~buffer basis =
  if Source.uri basis <> Source.uri buffer || not (String.equal (Source.text basis) (Source.text buffer)) then
    invalid_arg "a document's checked source must have its buffer's URI and text"

let update state ~name ?basis source =
  ignore (Theory_name.namespace name);
  check_size state source;
  Option.iter (check_basis ~buffer:source) basis;
  let key = Theory_name.to_string name in
  let previous = Names.find_opt key state.buffers in
  (match previous with
   | Some buffer ->
       if Source.uri source <> Source.uri buffer.view.buffer then
         invalid_arg "an open theory cannot change URI";
       if Source.version source <= Source.version buffer.view.buffer then
         invalid_arg "document version must increase"
   | None ->
       if Names.cardinal state.buffers >= state.limits.max_documents then
         invalid_arg "open document limit exceeded");
  Names.iter (fun candidate buffer ->
      if candidate <> key && Source.uri source = Source.uri buffer.view.buffer then
        invalid_arg "a source URI already belongs to another open theory") state.buffers;
  let state = invalidate state name in
  let dependencies = match previous with Some buffer -> buffer.dependencies | None -> Dependencies.empty in
  let view = {name; source = Option.value basis ~default:source; buffer = source; status = Pending} in
  {state with buffers = Names.add key {view; dependencies; ticket = None} state.buffers}

let share state ~name basis =
  let buffer = require state name in
  check_basis ~buffer:buffer.view.buffer basis;
  if basis == buffer.view.source then state
  else
    let state = invalidate state name in
    let buffer = require state name in
    {state with buffers = Names.add (Theory_name.to_string name) {buffer with view = {buffer.view with source = basis}} state.buffers}

let change state ~name ~version changes =
  if List.length changes > state.limits.max_changes then invalid_arg "document edit count limit exceeded";
  let buffer = require state name in
  let source = Source.change ~max_bytes:state.limits.max_document_bytes buffer.view.buffer ~version changes in
  update state ~name source

let close state name =
  ignore (require state name);
  let state = invalidate state name in
  {state with buffers = Names.remove (Theory_name.to_string name) state.buffers}

(* A job holds what its check reads and what its result is judged against,
   never the engine state it was captured from: that state's statuses hold
   every open document's previous checked entries. *)
type job = {
  name : Theory_name.t;
  ticket : ticket;
  sources : Source.t Names.t;  (** The open documents' checked sources. *)
  revisions : ticket Names.t;
  loader : loader;
}

and loader = Private of Theory_loader.t | Shared of Theory_loader.authority

let start state name =
  let buffer = require state name in
  let ticket = ref () in
  let next = {buffer with view = {buffer.view with status = Checking}; ticket = Some ticket} in
  let loader = match state.authority with Some authority -> Shared authority | None -> Private state.cache in
  {state with buffers = Names.add (Theory_name.to_string name) next state.buffers},
  {name; ticket; sources = Names.map (fun buffer -> buffer.view.source) state.buffers; revisions = state.revisions; loader}

type completion = Complete of Theory_loader.t * Theory_loader.entry | Rejected of failure | Stopped

type outcome = { job : job; dependencies : Dependencies.t; completion : completion }

let run ?jobs ?control ?backend ?on_progress ?on_activity ?(demand = Theory_scheduler.awaited ()) job ~read =
  let dependencies = ref Dependencies.empty in
  (* Cached theories keep their diagnostic reader. Capture source texts only,
     never the job itself. *)
  let sources = job.sources in
  let read name =
    let key = Theory_name.to_string name in
    dependencies := Dependencies.add key !dependencies;
    match Names.find_opt key sources with
    | Some source -> Ok source
    | None -> read name in
  let prefix = ref None in
  let on_failure (snapshot : Theory_document.prefix) =
    if Theory_name.components snapshot.document.name = Theory_name.components job.name then prefix := Some snapshot in
  let completion =
    try
      let load = match job.loader with
        | Private cache -> Theory_loader.load ?jobs ?control ?backend ~on_failure ?on_progress ?on_activity ~fork_proofs:true cache
        | Shared authority ->
            Theory_loader.shared_load ?jobs ?control ?backend ~on_failure ?on_progress ?on_activity ~fork_proofs:true
              ~requester:"the editor" authority in
      match Theory_scheduler.within demand (fun () -> load ~read job.name) with
      | Ok (cache, entry) -> Complete (cache, entry)
      | Error diagnostic -> Rejected {diagnostic; prefix = !prefix}
    with Search_control.Cancelled -> Stopped in
  {job; dependencies = !dependencies; completion}

let same_revision before after name =
  match Names.find_opt name before, Names.find_opt name after with
  | None, None -> true
  | Some a, Some b -> a == b
  | _ -> false

type finished = Installed | Stale | Cancelled | Superseded

let finish state outcome =
  let key = Theory_name.to_string outcome.job.name in
  match Names.find_opt key state.buffers with
  | Some buffer when (match buffer.ticket with Some ticket -> ticket == outcome.job.ticket | None -> false) ->
      let current = Dependencies.for_all
          (same_revision outcome.job.revisions state.revisions) outcome.dependencies in
      (* With an authority, the authority keeps the warm closure; a private
         cache would only pin this generation of it. *)
      let cache, status, finished = match outcome.completion with
        | Complete (cache, entry) when current ->
            (if Option.is_some state.authority then state.cache else cache), Checked entry, Installed
        | Rejected diagnostic when current -> state.cache, Failed diagnostic, Installed
        | Stopped -> state.cache, Pending, Cancelled
        | Complete _ | Rejected _ -> state.cache, Pending, Stale in
      let buffer = {view = {buffer.view with status}; dependencies = outcome.dependencies; ticket = None} in
      discard_idle_revisions {state with buffers = Names.add key buffer state.buffers; cache}, finished
  | _ -> state, Superseded
