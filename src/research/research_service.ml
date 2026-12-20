[@@@warning "+4"]

(** The research authority: private branches, experiments, jobs and source
    proposals behind the MCP tools; see the interface. *)
open Graded
module J = Graded_wire.Json
module S = Research_schemas
module Environment = Research_environment
module Branches = Research_branches
module Edits = Research_edits
module Handles = Research_handles

(* What a handle stands for. A batch names its members' edit tokens. *)
type value =
  | Context of Branches.context
  | Branch of Branches.branch
  | Edit of Edits.edit
  | Batch of string list
  | Job of {job : Research_scheduler.job; profile : Research_profile.t option}

let kind = function Context _ -> "context" | Branch _ -> "branch" | Edit _ -> "edit" | Batch _ -> "batch" | Job _ -> "job"

(* Runs under the handles lock; only request cancellation, never acquire the
   scheduler lock or wait for its child here. *)
let cancel_retired = function
  | Job {job; _} -> Research_scheduler.cancel_job job
  | Context _ | Branch _ | Edit _ | Batch _ -> ()

let job_reservation = 1024 * 1024

(* A context is charged only what it shares: its footprint, which every
   context and branch built on it shares, and its sources. A branch is
   charged its own text, trace and proof state, and shares its outcome's. *)
let weight = function
  | Context _ -> 0
  | Branch value -> Branches.retained_bytes value
  | Edit value -> String.length value.after
  | Batch _ -> 0
  | Job {profile; _} -> job_reservation + Option.fold ~none:0 ~some:Research_profile.reservation profile

let retains =
  let context (value : Branches.context) = value.footprint
    @ List.map Handles.source (Reflection_registry.sources (Theory.reflections value.theory)
                               @ Option.fold ~none:[] ~some:(fun (source, _) -> [source]) value.origin) in
  function
  | Context value -> context value
  | Branch value -> context (Branches.outcome value)
  | Edit value -> List.map Handles.source (Edits.base value
      :: Option.fold ~none:[] ~some:(fun (_, source) -> [source]) value.move_from)
  | Batch _ | Job _ -> []

(* The contexts one connection may hold at once: each may retain a theory
   of its own. *)
let context_limit = 128
let kind_limit = function "context" -> Some context_limit | _ -> None

(* What to do once a handle of a kind is gone with its connection or the
   server: a checkpoint restores contexts and branches, but not prepared
   edits or jobs. *)
let recovery = function
  | "edit" | "batch" ->
      "prepare the edits again with graded_commit after reconnecting or a server restart; an application already \
       made is replayed by graded_apply with its token and idempotency key"
  | "job" -> "submit the job again after reconnecting or a server restart, since a job ends with its connection"
  | _ -> "restore a checkpoint after reconnecting or a server restart"

type t = {
  environment : Environment.t;
  scheduler : Research_scheduler.t;
  handles : value Handles.t;
  stopping : bool Atomic.t;
  headless : bool;
  theory_images : Theory_image.t option;
  fallback : (unit -> string) option;
}

let obj fields = J.Object fields
let str text = J.String text
let refuse code message = Tool_failure.fail code message

(* An allocation estimate includes garbage, so only pressure a collection
   confirms, or a footprint near the machine's memory, drops disposable
   state, and the warm theory cache only for a call about to load theories,
   its least recently used entries first. Without a budget only the
   footprint can say so: compacting alone frees nothing the caches hold. *)
let relieve_pressure ?(keep_proposals = false) service ~loads_theories =
  Runtime_memory.reclaim ();
  if Runtime_memory.confirmed_pressure () || Runtime_memory.footprint_pressured () then (
    ignore (Proof_tools.clear service.environment.renderings);
    if loads_theories then ignore (Theory_loader.relieve_pressure ~keep_proposals service.environment.authority))

let loads_theories tool = List.mem tool ["graded_context"; "graded_commit"; "graded_apply"]

let create ?(jobs = Theory_scheduler.default_jobs ()) ?capacity ?(grace = 2.) ?authority ?backend ?theory_images ?(headless = false) ?fallback
    ?(before_install = fun (_ : string) -> ()) ?(after_install = fun (_ : string) -> ())
    ?(after_remove = fun (_ : string) -> ()) ~build ~root base =
  if jobs < 1 then invalid_arg "theory checking jobs must be positive";
  (* An admitted operation is either working on the processor, searching a
     proof or coordinating a load whose checks run on the theory pool, or
     waiting: for another load's check, for the pool's queue or for I/O.
     Twice the jobs keeps as many operations working as the processor runs
     theory checks while as many again wait, so that waiting operations do
     not leave cores idle; the domain budget bounds it. *)
  let capacity = Option.value ~default:(min Domain_budget.operations (2 * jobs)) capacity in
  if capacity < 1 then invalid_arg "research operation capacity must be positive";
  if not (Float.is_finite grace) || grace < 0. then invalid_arg "research grace must be finite and not negative";
  let workspace = Workspace.create root in
  let source_exists = Workspace.readable workspace in
  (* How long each tool's operations ran outlives the server, so that its
     successor's estimates of a wait need not start from priors alone. *)
  let history = try Some (Filename.concat (Workspace.state_directory workspace "scheduler") "durations.json")
    with Failure _ | Unix.Unix_error _ -> None in
  let authority = match authority, theory_images with
    | None, Some images -> Some (Theory_loader.authority ~source_exists ~verifier:(Theory_image.verifier images) base)
    | _ -> authority in
  {environment = Environment.create ~jobs ?authority ?backend ~before_install ~after_install ~after_remove ~build ~root base;
   scheduler = Research_scheduler.create ?history ~grace ~capacity ();
   handles = Handles.create ~weight ~retains ~kind_limit ~on_retire:cancel_retired ~recovery ~kind (); stopping = Atomic.make false; headless; theory_images;
   fallback}

let set_documents service documents = Atomic.set service.environment.documents documents

let attach_editor service = Atomic.set service.environment.editor true

let unsaved service uris = Edits.unsaved service.environment uris

let buffers service () = List.map (fun (document : Document_engine.document) ->
    {Research_socket.uri = Source.uri document.buffer; version = Source.version document.buffer; text = Source.text document.buffer})
    (Atomic.get service.environment.documents)

let empty service = Handles.total service.handles = 0

let idle service = Research_scheduler.idle service.scheduler

let issued service id = Handles.issued service.handles id
let handle_marker service = Handles.marker service.handles

let add service value = Handles.add service.handles value
let get service id = Handles.get service.handles id

let context service id = match get service id with
  | Context context -> context
  | Branch branch -> Branches.outcome branch
  | Edit _ | Batch _ | Job _ -> refuse "handle.kind" "expected a context or branch handle"
let branch service id = match get service id with
  | Branch branch -> branch
  | Context _ | Edit _ | Batch _ | Job _ -> refuse "handle.kind" "expected a proof branch handle"

(* A tool's parameters, which of them are required, the members of its
   successful results, and what a call does. *)
type definition = {
  properties : S.property list;
  required : string list;
  output : (string * J.t) list;
  call : J.t -> J.t;
}

(* The JSON Schemas of result members. *)
let typed kind = obj ["type", str kind]
let nullable kind = obj ["type", J.Array [str kind; str "null"]]
let enumerated names = obj ["type", str "string"; "enum", J.Array (List.map str names)]
let branch_output = [
  "branch", typed "string"; "parent", nullable "string";
  "scope", enumerated ["declaration"; "local_claim"; "proof_block"]; "status", enumerated ["open"; "proved"];
  "goalCount", typed "integer"; "goals", typed "array"; "context", typed "object";
  "grade", nullable "object"; "hypothesisCount", nullable "integer"; "hypotheses", typed "array";
  "trace", typed "array"; "profile", typed "object"; "warnings", typed "array"]

(* The parameters the tools share. *)
let include_state = S.flag "includeState"
    ~description:"Include full proof state (default false); otherwise inspect the returned branch when needed"
let full params = S.defaulted include_state ~default:false params
let new_branch service params branch = Branches.summary ~full:(full params) (add service (Branch branch)) branch

(* A result's warnings, as the call raised them, which a source check
   reports with its command: present only when there are some. *)
let with_warnings summary = function
  | [] -> summary
  | warnings -> obj (J.as_object summary @ ["warnings", J.Array (List.map Research_diagnostic.render warnings)])

(* [graded_context]: open a context, capture a live one, or extend one. *)
let context_tool service =
  let theory = S.text "theory" ~description:"Theory to load from the workspace; choose at most one of theory, imports, context or uri"
  and imports = S.texts "imports"
      ~description:"Combine checked imports into one private context without creating a source file; each is opened, as open import opens it, so its names and notation are usable unqualified, and the context is checked over the prelude, as a source theory importing them is; do not name the prelude"
  and parent = S.text "context" ~description:"Parent context to extend"
  and uri = S.text "uri" ~description:"Capture a live source context and optional resumable proof block"
  and version = S.integer "version" ~description:"The live document's version, as the editor numbers it; a later version refuses the capture"
  and line = S.integer "line" ~description:"Zero-based line of the position to capture"
  and character = S.integer "character" ~description:"Zero-based column of the position to capture, in UTF-16 code units"
  and declarations = S.text "declarations"
      ~description:"Complete checked source declarations in a private scratch theory; import and open import load and join their theory first, as in a source file" in
  let call params =
    let selectors = List.filter (fun present -> present)
        [S.present theory params; S.present imports params; S.present parent params; S.present uri params] in
    if List.length selectors > 1 then Tool_failure.invalid_argument "supply one of theory, imports, context or uri, not both";
    if not (S.present uri params) && (S.present version params || S.present line params || S.present character params) then
      Tool_failure.invalid_argument "version, line and character require uri";
    match S.optional parent params with
    | None when S.present uri params ->
        if S.present declarations params then Tool_failure.invalid_argument "declarations extend an opened context; do not combine them with uri";
        let uri = S.required uri params and version = S.required version params in
        let context, captured = Branches.capture_live service.environment ~uri ~version
            ~line:(S.required line params) ~character:(S.required character params) in
        obj ["context", str (add service (Context context)); "uri", str uri; "version", J.integer version;
             "branch", Option.fold ~none:J.Null ~some:(new_branch service params) captured]
    | None ->
        let context = Branches.open_context service.environment ?theory:(S.optional theory params)
            ?imports:(S.optional imports params) ?declarations:(S.optional declarations params) () in
        with_warnings (obj ["context", str (add service (Context context)); "theory", str (Theory_name.to_string (Theory.name context.theory));
                            "sourceCount", J.integer (List.length context.sources); "private", J.Bool true]) context.warnings
    | Some id ->
        let context = Branches.extend service.environment (context service id) (S.required declarations params) in
        with_warnings (obj ["context", str (add service (Context context)); "private", J.Bool true]) context.warnings in
  {properties = [S.property include_state; S.property theory; S.property imports; S.property parent; S.property uri;
                 S.property version; S.property line; S.property character; S.property declarations];
   required = [];
   output = ["context", typed "string"; "theory", typed "string"; "sourceCount", typed "integer"; "private", typed "boolean";
             "uri", typed "string"; "version", typed "integer"; "branch", nullable "object"; "warnings", typed "array"];
   call}

let formulate_tool service =
  let parent_context = S.text "context" ~description:"Pinned context for a declaration"
  and parent_branch = S.text "branch" ~description:"Parent branch for a scoped have/show/obtain/consider claim"
  and declaration = S.text "declaration" ~description:"One declaration or local claim, without by/proof" in
  {properties = [S.property include_state; S.property parent_context; S.property parent_branch; S.property declaration]; required = ["declaration"];
   output = branch_output;
   call = (fun params ->
     let text = S.required declaration params in
     let branch = match S.optional parent_context params, S.optional parent_branch params with
       | Some id, None -> Branches.formulate (context service id) text
       | None, Some id -> Branches.formulate_local ~handle:id (branch service id) text
       | _ -> Tool_failure.invalid_argument "supply exactly one of context or branch" in
     (* The statement's warnings come with the branch formulating it, as a
        source check reports them with its command. *)
     with_warnings (new_branch service params branch) branch.warnings)}

let experiment_tool service =
  let input = S.text "branch" ~description:"Input branch"
  and method_ = S.text "method" ~description:"One tactic script, such as intro; assumption"
  and commands = S.text "commands" ~description:"Structured commands, such as presume helper: P or have h: P by ..." in
  {properties = [S.property include_state; S.property input; S.property method_; S.property commands]; required = ["branch"];
   output = branch_output;
   call = (fun params ->
     let id = S.required input params in
     let original = branch service id in
     let step = match S.optional commands params, S.optional method_ params with
       | Some text, None -> Branches.Commands text
       | None, Some text -> Branches.Method text
       | _ -> Tool_failure.invalid_argument "supply exactly one of commands or method" in
     let derived = Branches.experiment ~parent:id original step in
     with_warnings (new_branch service params derived) derived.warnings)}

type view = State | Methods | Facts | Handles_held

let view = S.choice "view"
    ~description:"state (default) of a branch or context, the methods available, visible facts, or the handles this connection holds"
    ["state", State; "methods", Methods; "facts", Facts; "handles", Handles_held]

(* The theory's own methods follow the built-in ones: a method macro, by the
   name it is called by here, with its documentation if it has any and else
   the script it runs. *)
let methods theory =
  let macros = match theory with
    | None -> []
    | Some theory ->
        let known = List.map Ident.to_string (Theory.macro_names theory) in
        List.filter_map (fun canonical ->
            match Theory.find_macro theory canonical with
            | None -> None
            | Some macro ->
                let name = Namespace.shorten (Theory.scope theory) ~exists:(fun key -> List.mem key known) canonical in
                let description = match Theory.documentation theory {kind = Method; name = canonical} with
                  | Some documentation -> Documentation.text (Documentation.source documentation)
                  | None -> "A method macro: " ^ Source.slice macro.macro_script.range in
                Some (obj ["name", str (Ident.to_string name); "description", str description; "macro", J.Bool true]))
          (Theory.macro_names theory) in
  obj ["methods", J.Array (List.map (fun (name, description) ->
      obj ["name", str name; "description", str description]) Proof_method.documentation @ macros)]

(* A fact's origin by its theory and range; outside the root, as a
   diagnostic is located, in the agent's own text or by a file's URI. *)
let locate (environment : Environment.t) (range : Source.range) =
  match Workspace.name_of_uri environment.workspace (Source.uri range.source) with
  | name -> Some (obj ["theory", str (Theory_name.to_string name); "range", Lsp_json.range range])
  | exception Invalid_argument _ -> Research_diagnostic.location range

(* A handle the session holds, and what it stands for. *)
let describe_handle (id, value) =
  obj (("handle", str id) :: ("kind", str (kind value)) :: match value with
    | Context context -> ["theory", str (Theory_name.to_string (Theory.name context.theory))]
    | Branch branch ->
        ["status", str (if Option.is_some branch.theorem then "proved" else "open");
         "parent", Option.fold ~none:J.Null ~some:str branch.parent]
    | Edit edit -> ["status", str (Edits.Status.word (Edits.edit_status edit)); "uri", str (Source.uri (Edits.base edit))]
    | Batch members -> ["members", J.Array (List.map str members)]
    | Job {job; _} -> ["status", str (if Research_scheduler.job_running job then "running" else "finished")])

let inspect_tool service =
  let handle = S.text "handle" ~description:"Context or branch handle; omitted for the handles view"
  and query = S.text "query" ~description:"Case-insensitive name words; namesOnly=false also searches statements"
  and pattern = S.text "pattern"
      ~description:"Dictionary-aware first-order conclusion pattern, a proposition whose free names other than the goal's \
                    variables match any term, as in x + 0 = x; ?name is a term abbreviation, and (x : nat) fixes a type"
  and names_only = S.flag "namesOnly" ~description:"Match the query against fact names only (default true)"
  and compatible_only = S.flag "compatibleOnly" ~description:"Only facts whose grade is within the goal's allowance (default false)"
  and offset = S.bounded "offset" ~minimum:0 ~maximum:max_int
      ~description:"Zero-based index of the first fact returned (default 0); a reply with more facts gives nextOffset"
  and limit = S.bounded "limit" ~minimum:1 ~maximum:100 ~description:"The most facts returned, from 1 to 100 (default 20)"
  and grade_details = S.flag "gradeDetails"
      ~description:"Give each fact's grade as an object naming its world rather than as its label alone (default false)" in
  let target params = match S.optional handle params with
    | Some id -> id, get service id
    | None -> Tool_failure.invalid_argument "handle: required by the state, methods and facts views" in
  {properties = [S.property handle; S.property view; S.property query; S.property pattern; S.property names_only;
                 S.property compatible_only; S.property grade_details; S.property offset; S.property limit];
   required = [];
   output = ["branch", typed "string"; "context", typed "string"; "goals", typed "array"; "methods", typed "array";
             "items", typed "array"; "total", typed "integer"; "complete", typed "boolean"; "truncated", typed "boolean";
             "nextOffset", typed "integer"; "handles", typed "array"];
   call = (fun params ->
     match S.defaulted view ~default:State params with
     | Handles_held -> obj ["handles", J.Array (List.map describe_handle (Handles.owned service.handles))]
     | State -> (match target params with
         | id, Branch branch -> Branches.summary ~full:true id branch
         | id, Context context -> Branches.describe_context id context
         | _, (Edit _ | Batch _) -> refuse "handle.kind" "inspect prepared edits with graded_commit status"
         | _, Job _ -> refuse "handle.kind" "inspect jobs with graded_manage poll")
     | Methods -> methods (match target params with
         | _, Branch branch -> Some (Branches.language branch)
         | _, Context context -> Some context.theory
         | _, (Edit _ | Batch _ | Job _) -> None)
     | Facts ->
         let theory, fixed, abbreviations, goal, local = match target params with
           | _, Branch branch ->
               let view, goals = Proof_check.observe branch.state in
               view.language, view.variables, view.term_bindings, List.nth_opt goals 0, view.facts
           | _, Context context -> context.theory, [], [], None, []
           | _, (Edit _ | Batch _ | Job _) -> refuse "handle.kind" "expected a context or branch handle" in
         let environment = service.environment in
         (* A pattern that cannot be read is refused where the agent wrote it. *)
         let pattern = match S.defaulted pattern ~default:"" params with
           | "" -> None
           | text -> Some (Research_diagnostic.input (Research_diagnostic.agent_text "pattern" text)) in
         let request = {Proof_tools.text = S.defaulted query ~default:"" params; pattern;
                        compatible_only = S.defaulted compatible_only ~default:false params;
                        names_only = S.defaulted names_only ~default:true params;
                        offset = S.defaulted offset ~default:0 params; limit = S.defaulted limit ~default:20 params;
                        grades = (if S.defaulted grade_details ~default:false params then Details else Labels);
                        locate = locate environment} in
         let cancelled () = Option.iter Search_control.poll (Environment.active_control ()); false in
         let result = Proof_tools.search_context ~cancelled environment.renderings Plain
             ~theory ~fixed ~abbreviations ~goal ~local request in
         obj (("evidence", str "retrieval only; use a proof operation to check applicability") :: J.as_object result))}

type mode = Show_mode | Have_mode

let compose_tool service =
  let destination = S.text "branch" ~description:"Destination branch; omit to join a scoped helper into its saved parent"
  and helper = S.text "proof" ~description:"Proved helper branch"
  and mode = S.choice "mode" ~description:"show (discharge) or have (local fact)" ["show", Show_mode; "have", Have_mode]
  and name = S.text "name" ~description:"Local label for have" in
  {properties = [S.property include_state; S.property destination; S.property helper; S.property mode; S.property name];
   required = ["proof"]; output = branch_output;
   call = (fun params ->
     let child = branch service (S.required helper params) in
     (* A scoped helper joins the parent it was forked from, under that
        parent's own handle, which it records, rather than a new one. *)
     let parent, destination = match S.optional destination params with
       | Some id -> branch service id, Some id
       | None -> (match Branches.claim_parent child with
           | Some (handle, parent) -> parent, handle
           | None -> Tool_failure.invalid_argument "an independent declaration requires a destination branch") in
     let mode = match S.optional mode params, S.optional name params with
       | None, None -> None
       | (None | Some Show_mode), Some _ | Some Show_mode, None -> Some Branches.Show
       | Some Have_mode, _ -> Some (Branches.Have (S.required name params)) in
     new_branch service params (Branches.compose ?mode ?parent:destination ~proof:child parent))}

let compare_tool service =
  let left = S.text "left" ~description:"First branch" and right = S.text "right" ~description:"Second branch" in
  {properties = [S.property left; S.property right]; required = ["left"; "right"];
   output = ["sameTargetAndAllowance", typed "boolean"; "left", typed "object"; "right", typed "object";
             "leftGradeWithinRight", nullable "boolean"; "gradeEvidence", typed "string"];
   call = (fun params ->
     let left = S.required left params and right = S.required right params in
     Branches.compare ~left:(left, branch service left) ~right:(right, branch service right))}

let materialize_tool service =
  let proved = S.text "branch" ~description:"Proved branch"
  and theory = S.text "theory" ~description:"Destination theory for a standalone declaration; relocates private canonical names"
  and format = S.choice "format" ~description:"source (default) or document; returns only the requested representation"
      ["source", Branches.Source; "document", Branches.Document] in
  {properties = [S.property proved; S.property theory; S.property format]; required = ["branch"];
   output = ["scope", typed "string"; "source", typed "string"; "document", typed "string";
             "sourceTheory", typed "string"; "targetTheory", typed "string"; "relocations", typed "array";
             "replace", nullable "object"; "imports", typed "array";
             "semanticProofChecked", typed "boolean"; "destinationChecked", typed "boolean"];
   call = (fun params ->
     Branches.materialize ?theory:(S.optional theory params) (S.defaulted format ~default:Branches.Source params)
       (branch service (S.required proved params)))}

(* An edit token's results. *)
let edit_output = [
  "token", typed "string"; "status", typed "string"; "uri", typed "string"; "version", typed "integer";
  "baseDigest", nullable "string"; "moveFrom", nullable "object"; "delete", typed "boolean"; "sourceRemoved", typed "boolean";
  "importable", typed "boolean"; "diagnostic", nullable "object"; "joined", nullable "object"; "warnings", typed "array";
  "hints", typed "array"; "hintCounts", typed "object"; "hintsTruncated", typed "boolean"; "nextHintOffset", nullable "integer";
  "edits", typed "array"; "dependants", typed "array"; "dependantsChecked", typed "boolean";
  "replaced", typed "array"; "replayed", typed "boolean"; "saved", typed "boolean"; "refreshed", typed "boolean";
  "build", typed "string"; "trustedIdentity", typed "string"; "frontendIdentity", typed "string"]

(* A receipt names what checked it: the serving process's build, and the
   kernel and front end whose identities a theory image binds, so that a
   client can tell an edit checked by a stale process from a current one. *)
let checked_by service receipt =
  obj (J.as_object receipt @ ["build", str service.environment.build;
                              "trustedIdentity", str Graded.Trusted_identity.digest;
                              "frontendIdentity", str Graded.Frontend_identity.digest])

let token = S.text "token" ~description:"Prepared edit or batch token"

(* The member edits of a batch, each under its token. *)
let edit_of service member = match get service member with
  | Edit edit -> member, edit
  | Context _ | Branch _ | Batch _ | Job _ -> refuse "handle.unknown" "batch child was released"

(* [graded_commit]: prepare edits, refresh a stale token, and ask their
   status; nothing is written. *)
type commit_action = Prepare | Refresh | Status | Hints

let commit_action = S.choice "action" ~description:"prepare (default), refresh, status or hints"
    ["prepare", Prepare; "refresh", Refresh; "status", Status; "hints", Hints]

let max_batch_edits = 1024

let validate_batch_size count =
  if count < 1 || count > max_batch_edits then
    Tool_failure.invalid_argument (Printf.sprintf "a batch contains between 1 and %d file edits" max_batch_edits)

let commit_tool service =
  let edits = S.structured "edits"
      ~description:(Printf.sprintf "A batch of 1 to %d file edits, each with uri and one of text, textFile or replacements"
          max_batch_edits)
      (obj ["type", str "array";
            "minItems", J.integer 1; "maxItems", J.integer max_batch_edits;
            "items", obj ["type", str "object"; "properties", obj Edits.file_properties; "required", J.Array [str "uri"]]])
  and include_source = S.flag "includeSource" ~description:"Include exact before/after source with status (default false)"
  and hint_offset = S.integer "hintOffset" ~description:"Zero-based offset for action hints (default zero)"
  and check_dependants = S.flag "checkDependants"
      ~description:"When preparing, also check every theory beneath the root that imports an edited one, refusing an edit that breaks one (default true)"
  and every_error = S.flag "everyError"
      ~description:"When preparing, check an edited file that fails past each failed command and refuse with code commit.errors, \
                    listing every failure in errors, those not checked since they need a failed command naming it; \
                    no token is issued (default false)" in
  let discard created = List.iter (Handles.remove service.handles) created in
  (* Tokens are issued only once every file has been accepted; a failure
     issuing one releases those already issued. *)
  let issue ~dependants (prepared, report) =
    let created = ref [] in
    let hint_limit = Edits.batch_hint_limit (List.length prepared) in
    let receipts = try List.map (fun edit ->
        let token = add service (Edit edit) in
        created := token :: !created;
        Edits.prepared_receipt ~hint_limit token edit) prepared
      with exn -> discard !created; raise exn in
    receipts, List.rev !created, ["dependantsChecked", J.Bool dependants; "dependants", J.Array report] in
  let prepare ?publication params files =
    let dependants = S.defaulted check_dependants ~default:true params in
    issue ~dependants (Edits.prepare ?publication ~every_error:(S.defaulted every_error ~default:false params)
                         service.environment ~dependants files) in
  (* A refreshed token checks its importers as the stale one did, unless
     asked otherwise. *)
  let refresh params edits =
    let dependants = match S.optional check_dependants params with
      | Some dependants -> dependants
      | None -> List.exists (fun (edit : Edits.edit) -> Option.is_some edit.verdict.importer_guard) edits in
    issue ~dependants (Edits.refresh ~every_error:(S.defaulted every_error ~default:false params)
                         service.environment ~dependants edits) in
  let batch (receipts, created, checked) =
    try
      let token = add service (Batch created) in
      obj (["token", str token; "status", str "prepared"; "edits", J.Array receipts;
            "atomic", J.Bool false; "application", str "recoverable batch with per-file receipts"] @ checked)
    with exn -> discard created; raise exn in
  (* A refreshed token replaces the stale one, which is released, a batch
     before its members, so that the stale edits' sources are not retained. *)
  let retire ids = List.iter (Handles.remove service.handles) ids in
  let status ?hint_limit params id edit =
    Edits.status_with_source ?hint_limit service.environment id
      ~include_source:(S.defaulted include_source ~default:false params) edit in
  {properties = S.property commit_action :: Edits.file_properties
                @ [S.property edits; S.property token; S.property include_source; S.property check_dependants;
                   S.property every_error; S.property hint_offset];
   required = []; output = edit_output;
   call = (fun params ->
     checked_by service @@
     match S.defaulted commit_action ~default:Prepare params with
     | Prepare when S.present edits params ->
         (* Validate the raw array before decoding its members. Apart from
            giving the client the batch diagnostic at either boundary, this
            refuses an oversized request without traversing or checking any
            proposed source. The payload, source and checking budgets remain
            independent bounds on an admitted batch. *)
         let proposed = J.field "edits" J.as_array params in
         validate_batch_size (List.length proposed);
         let files = List.map Edits.decode_file proposed in
         batch (prepare ~publication:Edits.Batch_member params files)
     | Prepare ->
         let receipts, _, checked = prepare params [Edits.decode_file params] in
         obj (J.as_object (List.hd receipts) @ checked)
     | Refresh ->
         let id = S.required token params in
         if S.present edits params
         || List.exists (fun ((name, _) : S.property) -> Option.is_some (J.member_opt name params)) Edits.file_properties then
           Tool_failure.invalid_argument "a refresh takes the stale token, not edits";
         (match get service id with
          | Batch members ->
              let refreshed = batch (refresh params (List.map (fun member -> snd (edit_of service member)) members)) in
              retire (id :: members);
              refreshed
          | Edit {publication = Batch_member; _} ->
              refuse "commit.batch" "this edit belongs to a batch; refresh the batch token instead"
          | Edit ({publication = Standalone; _} as edit) ->
              let receipts, _, checked = refresh params [edit] in
              retire [id];
              obj (J.as_object (List.hd receipts) @ checked)
          | Context _ | Branch _ | Job _ -> refuse "handle.kind" "expected a prepared edit token")
     | Hints ->
         let id = S.required token params in
         let offset = S.defaulted hint_offset ~default:0 params in
         if offset < 0 then Tool_failure.invalid_argument "hintOffset must be nonnegative";
         (match get service id with
          | Edit edit -> Edits.hint_page service.environment id ~offset edit
          | Batch _ | Context _ | Branch _ | Job _ -> refuse "handle.kind" "expected a file edit token for hints")
     | Status ->
         let id = S.required token params in
         match get service id with
         | Batch members ->
             let hint_limit = Edits.batch_hint_limit (List.length members) in
             Edits.batch_receipt id (List.map (fun member -> let member, edit = edit_of service member in
                                                 edit, status ~hint_limit params member edit) members)
         | Edit {publication = Batch_member; _} ->
             refuse "commit.batch" "this edit belongs to a batch; ask the status of the batch token instead"
         | Edit ({publication = Standalone; _} as edit) -> status params id edit
         | Context _ | Branch _ | Job _ -> refuse "handle.kind" "expected a prepared edit token")}

(* [graded_apply]: write a prepared edit or batch under an idempotency key,
   rechecking a stale one first. An application may load theories to
   recheck, so it is a bounded operation, which waits for capacity and may
   be submitted as a job. *)
let apply_tool service =
  let key = S.text "idempotencyKey" ~description:"Stable key for this application; retrying with it replays a success" in
  {properties = [S.property token; S.property key]; required = ["token"; "idempotencyKey"]; output = edit_output;
   call = (fun params ->
     let id = S.required token params and key = S.required key params in
     if key = "" then Tool_failure.invalid_argument "idempotencyKey: cannot be empty";
     checked_by service @@
     match get service id with
     | exception (Tool_failure.Failed {code = "handle.unknown"; _} as unknown) ->
         Edits.replay service.environment ~token:id ~key ~unknown
     | Batch members -> Edits.apply_batch service.environment ~token:id ~key (List.map (edit_of service) members)
     | Edit {publication = Batch_member; _} ->
         refuse "commit.batch" "this edit belongs to a batch; apply the batch token instead"
     | Edit ({publication = Standalone; _} as edit) -> Edits.apply service.environment ~token:id ~key edit
     | Context _ | Branch _ | Job _ -> refuse "handle.kind" "expected a prepared edit token")}

(* The server's load as the owner's calls report it. *)
let load service ~owner =
  Research_load.to_json {operations = Research_scheduler.load service.scheduler ~owner;
                         theories = Theory_scheduler.usage ()}

(* Run a bounded operation on an attempt of its own, once the workspace has
   capacity for it; [work] observes the attempt's stop through the domain's
   cancellation. A call's limit counts the [spent] seconds it took before,
   and it refuses at once to queue beyond that limit; a job,
   which a client submits to wait its turn, does not. *)
let run_bounded ?indeterminate service ~tool ~budget ~spent ~cancelled work =
  let {Research_budget.steps; seconds; _} = budget in
  let activity = Domain.DLS.get Environment.activity_sink and owner = Handles.current ()
  and client = Handles.current_client () and job = Domain.DLS.get Environment.running_job
  and profile = Domain.DLS.get Environment.profile_sink in
  let on_stop () = Theory_loader.wake service.environment.authority in
  (* What the operation is doing, which the caller's heartbeat reports. *)
  let progress = Research_progress.create () in
  let heartbeat ~admitted ~counted =
    let doing = if not admitted then "queued for capacity"
      else Option.value ~default:"running" (Research_progress.text progress) in
    Mcp_server.report_progress (Printf.sprintf "%s: %s (%d s of %d s)" tool doing (int_of_float counted) seconds) in
  Research_scheduler.run ~on_stop ~heartbeat ?job ~spent ?indeterminate
    service.scheduler ~owner:(Handles.session ()) ~tool ~steps ~seconds ~cancelled
    ~discard:(Handles.discard service.handles) ~complete:(Handles.complete service.handles) (fun attempt ->
      Handles.with_current owner (fun () -> Handles.with_client client (fun () ->
      Environment.with_callbacks ~job ~profile ~cancelled:(fun () -> Research_scheduler.stopping attempt || cancelled ())
        ~activity:(fun event ->
          Research_progress.record progress event;
          (match event with
           | Waiting holder -> Research_scheduler.waiting_for attempt ~key:"" ("the theory lock, held by " ^ holder)
           | Acquired _ -> Research_scheduler.stopped_waiting attempt ~key:""
           | Awaiting (theory, requester) ->
               Research_scheduler.waiting_for attempt ~key:(Theory_name.to_string theory) (Environment.check_of requester theory)
           | Queued theory -> Research_scheduler.waiting_for attempt ~key:(Theory_name.to_string theory) (Environment.processor_for theory)
           | Checking theory | Finished theory -> Research_scheduler.stopped_waiting attempt ~key:(Theory_name.to_string theory)
           | Discovering _ | Closure _ | Commands _ | Checked _ | Check_failed _ | Surveying _ | Warned _ -> ());
          activity event) (fun () ->
          Research_scheduler.set_progress attempt (fun () -> Research_progress.json progress);
          work ()))))

(* What a call has used so far, as its result or failure reports it: how
   long it waited for a call worker before it began, when it began to queue
   for capacity and when it was admitted, in seconds after the call began,
   and the search control and theory steps of its request. Its attempt may
   run on another domain. *)
type meter = {
  waited : float;
  queued_from : float option Atomic.t;
  admitted : float option Atomic.t;
  control : Search_control.t option Atomic.t;
  request_steps : int ref option Atomic.t;
}

(* A call's usage [elapsed] seconds after it began: its search and theory
   steps, the time it waited for a worker and for capacity, and the time it
   has run since. *)
let usage_of meter ~elapsed =
  let milliseconds seconds = J.integer (int_of_float (Float.max 0. seconds *. 1000.)) in
  let queued_from = Atomic.get meter.queued_from and admitted = Atomic.get meter.admitted in
  let queued = match queued_from, admitted with
    | Some from, Some admitted -> admitted -. from
    | Some from, None -> elapsed -. from
    | None, _ -> 0. in
  let queued = meter.waited +. queued in
  obj ["searchSteps", J.integer (Option.fold ~none:0 ~some:Search_control.used (Atomic.get meter.control));
       "theorySteps", J.integer (Option.fold ~none:0 ~some:(!) (Atomic.get meter.request_steps));
       "queuedMilliseconds", milliseconds queued;
       "elapsedMilliseconds", milliseconds (Option.fold ~none:0. ~some:(fun admitted -> elapsed -. admitted) admitted)]

(* What every result reports of the call's usage. *)
let usage_output = "usage", obj ["type", str "object"; "properties", obj (List.map (fun name -> name, typed "integer")
    ["searchSteps"; "theorySteps"; "queuedMilliseconds"; "elapsedMilliseconds"])]

(* The warnings a stopped call reports, the first of those it raised; the
   rest it only counts. *)
let reported_warnings = 16

(* The tag of the agent making a call, which every tool takes, so that
   agents sharing a connection keep their handles apart. *)
let client_tag = S.text "client"
    ~description:"Optional tag naming the agent making this call, when several share the connection: the handles it creates \
                  are its own, which only calls with the same tag, or without a tag, can use, and a release with allExcept \
                  takes only them"

(* [bounded params] says whether a call is a bounded operation, run under its
   budget on an attempt of its own; any other call runs on the caller.
   [submits params] says whether the call submits a job, whose [seconds] may
   reach the job limit like those of the job itself. [prompt params] says
   whether the call must answer promptly however busy the call workers are,
   as status, polls, cancellations and releases must. *)
let tool ~service ?wrap ?(bounded = fun _ -> true) ?(submits = fun _ -> false) ?(prompt = fun _ -> false) ?(read_only = true)
    ?(destructive = false) ?(idempotent = false) ?indeterminate name description {properties; required; output; call} : Mcp_server.tool =
  let call = match wrap with Some wrap -> wrap name call | None -> call in
  let properties = properties @ List.filter (fun (name, _) -> not (List.mem_assoc name properties))
                                  (Research_budget.properties @ [S.property client_tag]) in
  {name; description; input_schema = S.object_schema ~required properties;
   output_schema = obj ["type", str "object"; "properties", obj (usage_output :: Research_load.output_schema :: output)];
   read_only; destructive; idempotent; prompt;
   call = (fun params ->
     let outer = Domain.DLS.get Environment.cancellation and request = Mcp_server.request_cancellation () in
     let cancelled () = Atomic.get service.stopping || outer () || request () in
     let started = Deadline.start () in
     let background = Option.is_some (Domain.DLS.get Environment.running_job) in
     let seconds = ref Research_budget.default_seconds in
     let meter = {waited = Mcp_server.request_waited (); queued_from = Atomic.make None; admitted = Atomic.make None;
                  control = Atomic.make None; request_steps = Atomic.make None} in
     (* A synchronous call's wall budget starts at transport receipt, before
        a call worker is available. Jobs instead start their limit on admission. *)
     let elapsed () = Deadline.elapsed started +. (if background then 0. else meter.waited) in
     let expired () = not background && bounded params && elapsed () >= float_of_int !seconds in
     let stopped_or_expired () = cancelled () || expired () in
     let usage () = usage_of meter ~elapsed:(Deadline.elapsed started) in
     let load () = load service ~owner:(Handles.session ()) in
     (* Warnings a check reports before its command completes, which a call
        stopped before it completed, perhaps while the proof of a statement
        more general than meant searched, still gives. *)
     let warned = Atomic.make (0, []) in
     let rec warn warning =
       let (count, kept) as before = Atomic.get warned in
       let after = count + 1, if count < reported_warnings then warning :: kept else kept in
       if not (Atomic.compare_and_set warned before after) then warn warning in
     let stopped (failure : Tool_failure.t) =
       (* What a computation stopped by the limit or a cancellation had met. *)
       let failure = match failure.code, Option.bind (Atomic.get meter.control) Search_control.stop_explanation with
         | ("research.timeout" | "research.cancelled"), Some notes -> {failure with error = failure.error ^ notes}
         | _ -> failure in
       match Atomic.get warned with
       | count, kept when count > 0 && List.mem failure.code ["research.timeout"; "research.cancelled"; "request.resource_limit"] ->
           let more = if count > reported_warnings then [Printf.sprintf "and %d more" (count - reported_warnings)] else [] in
           {failure with error = failure.error ^ "; before it stopped, checking warned: "
                                 ^ String.concat "; " (List.rev_map Research_diagnostic.text kept @ more)}
       | _ -> failure in
     (* Every outcome reports its usage and the server's load, a failure as
        much as a result. *)
     let failed (failure : Tool_failure.t) =
       raise (Tool_failure.Failed {(stopped failure) with usage = Some (usage ()); load = Some (load ())}) in
     try
       S.check properties required params;
       let budget = Research_budget.parse ~job:(background || submits params) params in
       seconds := budget.seconds;
       if stopped_or_expired () then raise Search_control.Cancelled;
       (* An apply needs the checked proposals to promote them after the
          write, even when a stale token also needs to load theories. *)
       if bounded params then
         relieve_pressure ~keep_proposals:(name = "graded_apply") service ~loads_theories:(loads_theories name);
       if bounded params && Runtime_memory.confirmed_pressure () then
         failed (Tool_failure.make ~retryable:true "resource.memory_pressure"
           "the server is near its configured memory budget; release unused handles or wait for active work to finish");
       let work () =
         Atomic.set meter.admitted (Some (Deadline.elapsed started));
         let own = Domain.DLS.get Environment.cancellation and sink = Domain.DLS.get Environment.activity_sink in
         Environment.with_callbacks ~cancelled:(fun () -> stopped_or_expired () || own ()) ~activity:(fun activity ->
             (* Only a warning is forwarded. *)
             (match[@warning "-4"] activity with Theory_loader.Warned (_, warning) -> warn warning | _ -> ());
             sink activity) (fun () ->
         fst (Environment.with_request budget (fun control ->
             Atomic.set meter.control (Some control);
             Atomic.set meter.request_steps (Environment.request_theory_steps ());
             Search_control.poll control;
             let result = call params in
             let result = obj (("usage", usage ()) :: J.as_object result @ ["load", load ()]) in
             (try ignore (J.encoded_size ~max_depth:120
                 ~max_bytes:(if background then 1024 * 1024 else Mcp_server.result_limit) result)
              with J.Unencodable _ -> refuse "response.unencodable" (Printf.sprintf "the result exceeds its transport allowance of %d bytes; ask for less in one call, such as fewer edits in a batch" (if background then 1024 * 1024 else Mcp_server.result_limit)));
             result))) in
       if bounded params then (
         Atomic.set meter.queued_from (Some (Deadline.elapsed started));
         (* The scheduler counts the time already spent toward the limit
            itself, so that it tells a limit reached from a cancellation. *)
         run_bounded ?indeterminate service ~tool:name ~budget ~spent:(elapsed ()) ~cancelled work)
       else (
         (* Only these recovery operations may bypass the heap guard. Other
            unbounded tools include source application and job submission. *)
         let recovery = name = "graded_status" || name = "graded_manage" &&
           (* Only these actions name a handle. *)
           (match[@warning "-4"] J.member_opt "action" params with
            | Some (J.String ("release" | "poll" | "profile" | "cancel" | "collect")) -> true
            | _ -> false) in
         if recovery then Runtime_memory.with_recovery work else work ())
     with exn ->
       let backtrace = Printexc.get_raw_backtrace () in
       let rec classify trace profile exn backtrace =
         let failed (failure : Tool_failure.t) = failed {failure with
             trace = (match trace with Some _ -> trace | None -> failure.trace);
             profile = (match profile with Some _ -> profile | None -> failure.profile)} in
         let fail ?diagnostic code error = failed (Tool_failure.make ?diagnostic code error) in
         match exn with
         | Environment.Traced_failure observed ->
             classify (Some observed.trace) (Some observed.profile) observed.cause observed.backtrace
         | Diagnostic.Rejected diagnostic ->
             fail ~diagnostic:(Research_diagnostic.render diagnostic) (Diagnostic.code_name diagnostic.code) (Research_diagnostic.text diagnostic)
         | Search_control.Cancelled ->
             let consequence = match indeterminate with
               | None -> "input handles are preserved"
               | Some advice -> "its outcome is indeterminate; " ^ advice in
             if elapsed () >= float_of_int !seconds && not (cancelled ()) then
               fail "research.timeout" (Printf.sprintf "the operation reached its %d s limit; %s" !seconds consequence)
             else fail "research.cancelled" ("operation cancelled; " ^ consequence)
         | Search_control.Resource_limit message when String.starts_with ~prefix:Search_control.memory_budget_reached message ->
             fail "request.resource_limit" (message ^ "; release unused research objects")
         | Search_control.Resource_limit message -> fail "request.resource_limit" message
         | exn -> match Tool_failure.of_exception exn with
           | Some failure -> failed failure
           | None -> Printexc.raise_with_backtrace exn backtrace in
       classify None None exn backtrace)}

let jobs_of values = List.filter_map (function Job {job; _} -> Some job | Context _ | Branch _ | Edit _ | Batch _ -> None) values

let close service =
  Atomic.set service.stopping true;
  Fun.protect ~finally:Research_scheduler.release_domains (fun () ->
      Research_scheduler.stop_jobs (jobs_of (Handles.values service.handles)))

(* A closed connection's jobs are cancelled and joined, and its handles released. *)
let end_session service owner =
  match Research_scheduler.detach service.scheduler owner with
  | () -> Research_scheduler.stop_jobs (jobs_of (Handles.end_session service.handles owner))
  | exception error ->
      let backtrace = Printexc.get_raw_backtrace () in
      (* The original failure is reported; an interruption while cleaning
         up still interrupts. *)
      (match Research_scheduler.stop_jobs (jobs_of (Handles.end_session service.handles owner)) with
       | () -> ()
       | exception Sys.Break -> raise Sys.Break
       | exception _ -> ());
      Printexc.raise_with_backtrace error backtrace

(* A tool call submitted as a background job runs with the job's
   cancellation and reports its progress to the job. *)
let submit service find ~tool ~arguments ~profile_theories params =
  (* [graded_manage] exposes the standard budget fields itself. Carry them
     into the submitted call unless that call gives a more specific value;
     otherwise a request for a long-running job silently receives the target
     tool's defaults. *)
  let arguments =
    let fields = J.as_object arguments in
    let inherit_field fields name =
      if List.mem_assoc name fields then fields
      else match J.member_opt name params with Some value -> (name, value) :: fields | None -> fields in
    J.Object (List.fold_left inherit_field fields ["maxSteps"; "seconds"; "trace"]) in
  let target = match find tool with
    | Some (target, bounded) when bounded arguments -> target
    | _ -> Tool_failure.invalid_argument "only bounded research operations, commit preparation and applications can be submitted as jobs" in
  let budget = Research_budget.parse ~job:true arguments in
  let profile =
    if not profile_theories then None
    else (
      let named_theory = S.optional (S.text "theory") arguments in
      let plain_theory = Option.fold ~none:false
          ~some:(fun theory -> theory <> Theory_name.to_string (Theory.name service.environment.base)) named_theory in
      if tool <> "graded_context" || not plain_theory
         || List.exists (fun name -> Option.is_some (J.member_opt name arguments)) ["imports"; "context"; "uri"; "declarations"]
      then Tool_failure.invalid_argument "theoryProfile requires a graded_context job with a named workspace theory";
      if budget.trace then Tool_failure.invalid_argument "theoryProfile cannot be combined with trace";
      Some (Research_profile.create ())) in
  let reserved = job_reservation + Option.fold ~none:0 ~some:Research_profile.reservation profile in
  let owner = Handles.current () and client = Handles.current_client () in
  (* Store the opaque ID without allocating an optional wrapper after the
     handle table has published it. The flag alone marks ownership. *)
  let handle = ref "" and owns_handle = ref false in
  let job_cancelled = ref (fun () -> false) in
  let retain value = Handles.with_current owner (fun () ->
    let bytes = J.retained_bytes ~max_bytes:(Handles.owner_byte_limit - reserved)
        ~poll:(fun () -> if (!job_cancelled) () then raise Search_control.Cancelled) value in
    Handles.resize service.handles !handle ~weight:(reserved + bytes)) in
  let job = try Research_scheduler.start_job ~retain
      ~admit:(fun job ->
        let cancelled () = Research_scheduler.job_cancelled job in
        let id = add service (Job {job; profile}) in job_cancelled := cancelled; handle := id; owns_handle := true)
      service.scheduler (fun job ->
      let progress = Research_progress.create () in
      (* The job runs as the client that submitted it. *)
      Handles.with_current owner (fun () -> Handles.with_client client (fun () ->
      let observer = Option.map (fun profile ->
          let started = Deadline.start () in
          {Theory_loader.now = (fun () -> Deadline.elapsed started); report = Research_profile.record profile}) profile in
      Environment.with_callbacks ~job:(Some job) ~profile:observer
        ~cancelled:(fun () -> Research_scheduler.job_cancelled job) ~activity:(Research_progress.record progress) (fun () ->
          Research_scheduler.set_job_progress job (fun () -> Research_progress.json progress);
          try Ok (target.Mcp_server.call arguments) with
          | Tool_failure.Failed failure -> Error (Tool_failure.to_json failure)))))
    with exn -> if !owns_handle then Handles.remove service.handles !handle; raise exn in
  Research_scheduler.job_status !handle job

(* The handles a release names: those given, or every handle but those
   kept, with a batch's member edits; a running job is kept by [allExcept]
   and refuses an explicit release. A member edit goes only with its batch. *)
let release_plan ~given ~kept tagged =
  let owned = List.map (fun (id, _, value) -> id, value) tagged in
  let value id = match List.assoc_opt id owned with
    | Some value -> value
    | None -> refuse "handle.unknown" ("unknown or released research handle " ^ id ^ "; a connection releases only the handles it holds") in
  let members id = match value id with Batch members -> members | Context _ | Branch _ | Edit _ | Job _ -> [] in
  let running id = match value id with Job {job; _} -> Research_scheduler.job_running job | Context _ | Branch _ | Edit _ | Batch _ -> false in
  let selected = match given, kept with
    | Some ids, None -> ids
    | None, Some kept ->
        (* A bulk release by an untagged call would take other clients'
           handles with it. *)
        let clients = List.sort_uniq Stdlib.compare (List.map (fun (_, client, _) -> client) tagged) in
        if Handles.current_client () = None && List.length clients > 1 then
          refuse "handle.shared"
            (Printf.sprintf "this connection holds handles of %d clients (%s); release with allExcept as one of them, \
                             giving its client, or name the handles to release"
               (List.length clients)
               (String.concat ", " (List.map (Option.fold ~none:"untagged calls" ~some:(Printf.sprintf "client %s")) clients)));
        let kept = kept @ List.concat_map members kept in
        List.filter (fun (id, _) -> not (List.mem id kept || running id)) owned |> List.map fst
    | _ -> Tool_failure.invalid_argument "supply exactly one of handles or allExcept" in
  let selected = List.sort_uniq String.compare (selected @ List.concat_map members selected) in
  List.iter (fun id ->
      if running id then refuse "job.running" "cancel and poll a running job before releasing it";
      if List.exists (fun (batch, value) -> not (List.mem batch selected)
                                            && (match value with Batch members -> List.mem id members | Context _ | Branch _ | Edit _ | Job _ -> false)) owned then
        refuse "handle.in_use" "release the containing batch before its child edit tokens") selected;
  selected

type manage_action = Checkpoint | Restore | Release | Submit | Poll | Profile | Cancel | Prune_checkpoints | Collect
type checkpoint_format = File | Inline

let manage_action = S.choice "action" ~description:"checkpoint, restore, release, submit, poll, profile, cancel, collect, or explicitly pruneCheckpoints"
    ["checkpoint", Checkpoint; "restore", Restore; "release", Release; "submit", Submit; "poll", Poll; "profile", Profile; "cancel", Cancel;
     "pruneCheckpoints", Prune_checkpoints; "collect", Collect]

let manage_tool service find =
  let handle = S.text "handle" ~description:"For checkpoint, the branch; for poll, profile and cancel, the job"
  and handles = S.texts "handles" ~description:"For release: the handles to release; a batch takes its member edits with it"
  and all_except = S.texts "allExcept"
      ~description:"For release: release every handle this client holds except these, their batches' member edits and running jobs; \
                    refused without a client while several clients hold handles"
  and tool = S.text "tool" ~description:"Research tool, graded_commit preparing, or graded_apply, to submit as a background job"
  and arguments = S.structured "arguments" ~description:"The submitted tool's arguments" (obj ["type", str "object"])
  and profile_theories = S.flag "theoryProfile"
      ~description:"For submit: retain timing and up to five slow commands for each theory loaded by a named graded_context without trace"
  and profile_offset = S.bounded "offset" ~minimum:0 ~maximum:1_000_000
      ~description:"For profile: zero-based row offset in canonical closure order (default 0)"
  and profile_limit = S.bounded "limit" ~minimum:1 ~maximum:200
      ~description:"For profile: maximum number of theory rows to return (default 100)"
  and wait_seconds = S.bounded "waitSeconds" ~minimum:0 ~maximum:Research_budget.max_seconds
      ~description:"For poll: wait up to this many seconds, and at most the call's seconds, for the job to finish before answering (default 0); cancelling the call stops the wait"
  and checkpoint_path = S.text "checkpointPath"
      ~description:"Absolute saved checkpoint path to restore; avoids transferring source through the conversation"
  and format = S.choice "format" ~description:"For checkpoint: file (default, returns checkpointPath) or inline (returns the full portable recipe)"
      ["file", File; "inline", Inline]
  and older_than_days = S.bounded "olderThanDays" ~minimum:1 ~maximum:36500
      ~description:"For pruneCheckpoints: required retention period; remove generated checkpoint files older than this many days"
  and checkpoint = S.structured "checkpoint" ~description:"Inline recipe to restore; prefer checkpointPath" (obj ["type", str "object"]) in
  {properties = [S.property manage_action; S.property handle; S.property handles; S.property all_except; S.property tool;
                 S.property arguments; S.property wait_seconds; S.property checkpoint_path; S.property format;
                 S.property checkpoint; S.property older_than_days; S.property profile_theories;
                 S.property profile_offset; S.property profile_limit];
   required = ["action"];
   output = ["status", typed "string"; "checkpointPath", typed "string"; "checkpoint", typed "object"; "branch", typed "string";
             "job", typed "string"; "state", typed "string"; "cancellationRequested", typed "boolean";
             "elapsedSeconds", typed "integer"; "queuedSeconds", typed "integer"; "admittedSeconds", typed "integer";
             "limitSeconds", typed "integer"; "deadlineSeconds", typed "integer"; "waitingFor", typed "array";
             "progress", nullable "object"; "result", typed "object"; "failure", typed "object";
             "theoryProfile", typed "object";
             "released", typed "array"; "removed", typed "integer";
             "majorHeapBytes", typed "integer"; "liveBytesAtLastGC", typed "integer"; "compacted", typed "boolean"; "cacheTrim", typed "object"];
   call = (fun params ->
     match S.required manage_action params with
     | Checkpoint ->
         let recipe = Branches.checkpoint (branch service (S.required handle params)) in
         (match S.defaulted format ~default:File params with
          | File -> Research_checkpoint.save service.environment.workspace recipe
          | Inline -> obj ["checkpoint", recipe])
     | Restore ->
         let recipe = match S.optional checkpoint_path params, S.optional checkpoint params with
           | Some path, None -> Research_checkpoint.read path
           | None, Some recipe -> recipe
           | _ -> Tool_failure.invalid_argument "supply exactly one of checkpointPath or checkpoint" in
         let branch = Branches.restore service.environment recipe in
         Branches.receipt (add service (Branch branch)) branch
     | Submit ->
         submit service find ~tool:(S.required tool params) ~arguments:(S.required arguments params)
           ~profile_theories:(S.defaulted profile_theories ~default:false params) params
     | Profile ->
         let id = S.required handle params in
         (match get service id with
          | Job {job; profile = Some profile} ->
              let page = Research_profile.page profile ~running:(Research_scheduler.job_running job)
                  ~offset:(S.defaulted profile_offset ~default:0 params)
                  ~limit:(S.defaulted profile_limit ~default:100 params) in
              obj ["job", str id; "theoryProfile", page]
          | Job {profile = None; _} -> refuse "job.no_profile" "this job was submitted without theoryProfile"
          | Context _ | Branch _ | Edit _ | Batch _ -> refuse "handle.kind" "expected a job handle")
     | (Poll | Cancel) as action ->
         let id = S.required handle params in
         let job = match get service id with
           | Job {job; _} -> job
           | Context _ | Branch _ | Edit _ | Batch _ -> refuse "handle.kind" "expected a job handle" in
         if action = Cancel then Research_scheduler.cancel_job job
         else (
           let cancelled = Domain.DLS.get Environment.cancellation in
           (* The wait ends within the poll's own seconds, counted from its
              arrival, however long it waited for a worker. *)
           let limit = Float.min (float_of_int (S.defaulted wait_seconds ~default:0 params))
               (float_of_int (Research_budget.parse params).seconds -. Mcp_server.request_waited ()) in
           Research_scheduler.await_job job ~seconds:(Float.max 0. limit) ~cancelled;
           if cancelled () then raise Search_control.Cancelled);
         Research_scheduler.join_job job;
         Research_scheduler.job_status id job
     | Collect ->
         (* Explicit reclamation requests drop disposable server ownership
            even without a configured hard budget. Never wait for authority
            publication; report busy rather than silently claiming a trim. *)
         let renderings = Proof_tools.clear service.environment.renderings in
         let trimmed = Theory_loader.trim_caches service.environment.authority in
         let compacted = Option.is_some trimmed && Runtime_memory.compact () in
         let memory = Runtime_memory.usage () in
         let status, hot, proposals, failures = match trimmed with
           | None -> "busy", 0, 0, 0
           | Some trimmed -> "trimmed", trimmed.hot, trimmed.proposals, trimmed.failures in
         obj ["majorHeapBytes", J.integer memory.heap_bytes; "liveBytesAtLastGC", J.integer memory.live_bytes;
              "compacted", J.Bool compacted;
              "cacheTrim", obj ["status", str status; "renderings", J.integer renderings; "hot", J.integer hot;
                                "proposals", J.integer proposals; "failures", J.integer failures]]
     | Prune_checkpoints ->
         let removed = Research_checkpoint.collect service.environment.workspace
             ~older_than_days:(S.required older_than_days params) in
         obj ["removed", J.integer removed]
     | Release ->
         let released = Handles.release service.handles
             (release_plan ~given:(S.optional handles params) ~kept:(S.optional all_except params)) in
         (* Job admission takes the scheduler lock before the handle lock.
            Join only after atomic selection/removal released the latter. *)
         List.iter Research_scheduler.join_job (jobs_of (List.map snd released));
         relieve_pressure service ~loads_theories:false;
         obj ["released", J.Array (List.map (fun (id, _) -> str id) released)])}

(* What the theory pool and authority are doing, across every load of the
   process, the editor's among them. *)
let theory_traffic service =
  let pool = Theory_scheduler.usage () and traffic = Theory_loader.traffic service.environment.authority in
  let check (check : Theory_loader.active_check) =
    let command = match check.next with
      | Some range ->
          let line, heading = Research_progress.locate range in
          ["line", J.integer line; "command", str heading]
      | None -> [] in
    obj (["theory", str check.theory_name; "by", str check.requester;
          "awaitedBy", J.integer check.followers; "awaited", J.Bool check.awaited;
          "commands", J.integer check.commands] @ command) in
  ["theoryPool", obj ["checking", J.integer pool.running; "discovering", J.integer pool.assisting;
                      "queued", J.integer pool.queued; "queuedAwaited", J.integer pool.awaited;
                      "blocked", J.integer pool.blocked; "workers", J.integer pool.workers;
                      "cores", J.integer pool.limit; "admitting", J.integer pool.admitting;
                      "oldestQueuedSeconds", J.integer (int_of_float (Float.ceil pool.oldest_queued_seconds))];
   "theoryLock", (match traffic.holder with Some holder -> str holder | None -> J.Null);
   "theoryLoads", J.Array (List.map (fun (load, awaited) -> obj ["load", str load; "awaited", J.Bool awaited]) traffic.loads);
   "theoryChecks", J.Array (List.map check traffic.checks)]

let status_tool service =
  {properties = []; required = [];
   output = ["workspace", typed "string"; "objects", typed "integer"; "connections", typed "integer";
             "build", typed "string"; "ocamlVersion", typed "string";
             "processId", typed "integer";
             "engine", enumerated ["editor"; "shared-headless"; "standalone"]; "fallback", nullable "string";
             "available", typed "boolean"];
   call = (fun _ ->
      let owner = Handles.session () and environment = service.environment in
      let pressure = Runtime_memory.confirmed_pressure () in
      let memory = Runtime_memory.usage () in
      let cache = Theory_loader.cache_usage environment.authority in
      obj (["artefacts", (match service.theory_images with
                | Some images -> Theory_image.json images
                | None -> Theory_image.off_json ());
            "theoryCache", obj ["hot", J.integer cache.hot; "hotEstimatedBytes", J.integer cache.hot_bytes;
                                "canonical", J.integer cache.canonical;
                                "withResults", J.integer cache.with_results;
                                "proposals", J.integer cache.proposals; "failures", J.integer cache.failures];
            "memory", obj ["majorHeapBytes", J.integer memory.heap_bytes;
                           "liveBytesAtLastGC", J.integer memory.live_bytes;
                           "estimatedLiveBytes", J.integer memory.estimated_live_bytes;
                           "footprintBytes", Option.fold ~none:J.Null ~some:J.integer memory.footprint_bytes;
                           "physicalBytes", Option.fold ~none:J.Null ~some:J.integer memory.physical_bytes;
                           "availableBytes", Option.fold ~none:J.Null ~some:J.integer memory.available_bytes;
                           "budgetBytes", Option.fold ~none:J.Null ~some:J.integer memory.limit_bytes;
                           "budgetSource", str (match memory.budget_source with
                               | Runtime_memory.Explicit -> "explicit" | Disabled -> "disabled");
                           "majorCollections", J.integer memory.major_collections;
                           "minorCollections", J.integer memory.minor_collections;
                           "pressure", J.Bool pressure];
            "workspace", str environment.root; "objects", J.integer (Handles.held service.handles owner);
            "workspaceObjects", J.integer (Handles.total service.handles);
            "retainedSourceBytes", J.integer (Handles.retained_bytes service.handles); "connections", J.integer (Handles.sessions service.handles);
            "pendingHandleAttempts", J.integer (Handles.pending_attempts service.handles)]
           @ Research_scheduler.status service.scheduler ~owner
           @ theory_traffic service
           @ ["liveDocuments", J.integer (List.length (Atomic.get environment.documents));
              "engine", str (if Atomic.get environment.editor then "editor" else if service.headless then "shared-headless" else "standalone");
              "fallback", (match service.fallback with Some reason -> str (reason ()) | None -> J.Null);
              "ocamlVersion", str Sys.ocaml_version;
              "processId", J.integer (Unix.getpid ()); "build", str environment.build;
              "theoryJobs", J.integer environment.jobs;
              "available", J.Bool (not (Atomic.get service.stopping) && Research_scheduler.available service.scheduler && not pressure)]))}

let tools ?wrap service =
  let pending = Handles.reserve_session service.handles in
  let owner = Handles.pending_owner pending in
  (* Every call runs as this session, and as the client it names, or else
     as the one that submitted the job running it, if any. *)
  let in_session call params =
    let client = match S.optional client_tag params with
      | Some tag when tag = "" || String.length tag > 64 -> Tool_failure.invalid_argument "client must be a tag of 1 to 64 characters"
      | Some tag -> Some tag
      | None -> Handles.current_client () in
    Handles.with_current (Some owner) (fun () -> Handles.with_client client (fun () -> call params)) in
  (* Submission finds its target among these same tools. *)
  let table = ref [] in
  let find name = List.assoc_opt name !table in
  let defined = ref [] in
  let tool ?bounded ?submits ?prompt ?read_only ?destructive ?idempotent ?indeterminate name description definition =
    let tool = tool ~service ?wrap ?bounded ?submits ?prompt ?read_only ?destructive ?idempotent ?indeterminate name description
        definition in
    let tool = {tool with call = in_session tool.call} in
    defined := (name, (tool, Option.value ~default:(fun _ -> true) bounded)) :: !defined;
    tool in
  let tools = [
  tool ~bounded:(fun _ -> false) ~prompt:(fun _ -> true) "graded_status" "Inspect the research authority and resource usage: every connection's operations with their tool, state and what they wait for, the theory pool's use against the cores, the loads and checks under way and who holds the theory lock, abandoned operations, and how long each tool's operations typically run. Like every result, it carries load, the compact account to pace calls by." (status_tool service);
  tool "graded_context" "Open a pinned theory context, or extend a context privately with checked declarations. No source file changes. Omit theory and imports for the Foundation alone, which has no prelude until a declaration imports something."
    (context_tool service);
  tool "graded_formulate" "Prepare a conjecture or construction without publishing it. Supply a source declaration without its proof, e.g. lemma identity: shows p ==> p, or quotient/instance/specification/termination declaration. Warnings about the statement, such as a name read as a variable because the theory declaring it as a constant is not imported, come with the branch."
    (formulate_tool service);
  tool "graded_experiment" "Execute a bounded method or structured commands on an immutable branch. Returns a new branch; the input remains available for alternative strategies. Proved means kernel reconstruction and declaration finalization succeeded."
    (experiment_tool service);
  tool ~bounded:(fun params -> S.optional view params <> Some Handles_held)
    "graded_inspect" "Inspect proof state, available methods, or retrieve visible checked facts, a page at a time; or list the handles this connection holds. Fact retrieval does not establish applicability; each fact's location names its theory and range, positions zero-based in UTF-16 code units."
    (inspect_tool service);
  tool "graded_compose" "Discharge a pending obligation with an independently proved lemma, or introduce it as a local have. Scoped claims join their checked certificate; independent declarations replay in the destination lexical context. No unproved helper is promoted to evidence."
    (compose_tool service);
  tool "graded_compare" "Compare competing strategies for the same goal and their actual grades." (compare_tool service);
  tool "graded_materialize" "Render a proved branch as source with its scratch declarations. No source file is changed."
    (materialize_tool service);
  tool ~bounded:(fun params -> S.defaulted commit_action ~default:Prepare params <> Status)
    "graded_commit" "Prepare and recheck exact source text, returning a token that graded_apply writes; refresh a stale token; report a token's status; or page through one file edit's hints. Nothing is written here. Each file is given as complete text, as textFile, the absolute path of a file holding its complete text, or as replacements [{old, new}] applied in order to its current content; each old must occur exactly once at that point, and a new file needs text or textFile unless it is a move destination. A textFile must be a regular file the server's user owns, beneath the system's temporary directory and outside the theory root, or preparing refuses it with code commit.text_file; it is checked exactly as inline text, the receipt gives its path and digest, and applying writes the text checked, refusing with code commit.text_file_changed once the file no longer holds it. An edit may include moveFrom {uri, baseDigest}: preparation checks the source digest, removes that theory from the virtual workspace, and checks the renamed destination and every old or new importer together. A move gives the destination's complete text, or at least one replacement applied to the source's text, such as one renaming its theory header. Move sources and destinations may not overlap or form chains, and replacing an existing move destination requires its baseDigest. An edit {uri, delete: {baseDigest}} deletes that file instead: preparation checks its digest and removes the theory from the virtual workspace, and refuses with code commit.importers unless every theory importing it directly is edited, moved or deleted in the same batch, whether or not dependants are checked, and with code commit.links unless every theory whose documentation links to it by theory@ is too; deletions may share a batch with moves and edits. A destination or move source with unsaved editor changes is refused, and everything else is checked as it is on disk. Preparing also checks the theories that import an edited or moved file, and refuses an edit that makes a later command of its file, or an importing theory, fail where it did not before, naming every theory it breaks with its diagnostic and the importers blocked beneath a broken one, which are not checked; an importer that only imports is joined over the imports at hand instead (status \"imports only\", with the imports left out in unjoinedImports), and the theories importing it are checked; so is an edited file whose new text only imports, such as a directory's owner, rather than checked by loading every theory it imports: its imports in the batch are checked, the rest joined from warm checks or left out, and its receipt's joined is {status: \"imports only\", unjoinedImports, uncheckedReferences}, the last listing the references to declarations its documentation could not resolve without the imports left out, which are not checked; joined is null for a file checked in full; a failure the file already had leaves it appliable but not importable. In a library, an edited file that gains a style finding its original lacks (findings are matched by message and line text, and a finding of the whole file, such as a qualifier written three times or more, by message and measure wherever its first use moves, so existing ones never refuse it unless the edit raises that measure) is refused before checking with code commit.style, whose errors give each file as {theory, uri, status: \"style\", findings: [{line, message, corrected}], replacements: [{old, new}]}; the replacements, applied after the edit's own, correct the findings marked corrected, and the rest need judgement. An edited file whose documentation warns, such as a reference [`kind@name`] whose kind or declaration does not exist, is refused with code commit.documentation, whose errors give each warning as {theory, status: \"documentation\", needs, diagnostic}; any other warning in an edited file, such as statement.excess_grade or statement.redundant_grade, leaves the edit appliable and is listed in its receipt's warnings, since the library's validation fails on it. With everyError, an edited file that fails is checked past each failed command, and preparing is refused with code commit.errors, whose errors give each failure as {theory, status, needs, diagnostic}: status failed for a command that failed of itself, unavailable for one not checked since it mentions a name a failed command declares, or lies in a scope one failed to open, as needs names, and blocked for a file beneath a failed import; no token is issued. A prepared edit's hints give, as diagnostics that never refuse it, each notation.available and syntax.redundant_parentheses hint of its file: an application of a constant written by name where notation in scope displays it, a term written with notation where another notation in scope writes more of it (a ≠ b for ¬(a = b)), with the display as the fix, a lambda the printer displays as an operator section, and grouping parentheses the mathematics reads the same without, with their removal as the fix; it lists up to 20 per file and at most 160 per batch, counts every hint by code in hintCounts, and sets hintsTruncated when it lists fewer than it counts. Use action hints on a file edit token and follow nextHintOffset with hintOffset to read all hints. A prepared edit reports the baseDigest, the content digest, of the file it replaces; given baseDigest, preparing refuses with code commit.destination_changed a destination whose content is no longer that. A token gone stale, once a theory it checked, or an importer it rechecked or joined, has changed, as another apply usually makes it, is rechecked by graded_apply itself, and can be rechecked without applying it with action refresh and that token rather than resent: its edits are prepared again as the same text against the same base digests, move-source digests and textFile content, exactly as a fresh prepare checks them, rechecking or joining every importer and reusing warm checks, and a new token is issued, the old one being released; checkDependants defaults to what the old token checked. A refresh is refused with the code a fresh prepare gives when the edits no longer fit, such as commit.destination_changed or commit.text_file_changed, and with commit.applied for a token applied in whole or in part. Batches take edits [{uri, version?, baseDigest?, moveFrom?, text | textFile | replacements} | {uri, delete: {baseDigest}}]. Preparing checks every theory it needs within the call's seconds, waiting first for capacity, and awaiting rather than repeating another load's check of a theory it needs; a long prepare can be submitted as a job with graded_manage submit and polled. A prepare that would spend its whole limit queued is refused at once as capacity.saturated with retryAfterSeconds; while load is high, batch related edits into one prepare and put off preparing theories low in the import graph, whose importers must all be rechecked."
    (commit_tool service);
  tool ~read_only:false ~destructive:true ~idempotent:true
    ~indeterminate:"the application may have changed files, or may still change them; apply the token again \
                    with the same idempotency key, which waits for it, then replays a success, resumes a partial \
                    application or retries a refusal"
    "graded_apply" "Write a prepared edit or batch token's files under an idempotency key. Each destination is atomically replaced on disk, creating missing directories beneath the root; a move then removes its digest-checked source and synchronises that directory, and a deletion removes its digest-checked file and synchronises that directory. An open editor reloads an affected file, and unsaved changes to a destination, move source or deleted file refuse it, as does a destination or move source changed since preparing (commit.destination_changed, commit.source_changed). A token gone stale since preparing, because a theory it checked or an importer it rechecked or joined has changed, as another apply usually makes it, is rechecked as graded_commit refresh would recheck it, with its importers when they were checked before: first without waiting for another application, and again holding the workspace's commit lock if what that check read changed meanwhile, so that it is published only on a check of exactly the dependencies on disk and cannot starve while others land; the receipt then has refreshed: true, dependantsChecked and the importers' report as dependants. A recheck that fails refuses the application, with nothing changed, under the code and diagnostics a prepare gives, such as commit.breaks, and the token stays stale; commit.dependency_changed remains only for a file another writer changed outside the lock during that recheck. Applying is a bounded operation like a prepare, spending its seconds and waiting for capacity; give a stale token seconds enough for its recheck, or submit the application as a job with graded_manage submit. The wait for another application observes the call's seconds and cancellation, and one stopped changes nothing. Applications to a workspace are served in the order they began to wait; other applications wait while a recheck holds the lock, but preparing, experiments and reads do not. A batch stages every destination before replacing any, so a file that cannot be staged refuses the batch with nothing replaced. Installation remains recoverable per file rather than transactional across a batch: a failed source removal can leave the checked destination installed beside its source, while a failure after unlinking records the absent source with its directory sync pending; retrying the same token resumes that member, guarding only the files still to change. Its receipt lists every destination replaced or source removed, and each file's hints as a prepare's receipt bounds them. A durable intent binds the idempotency key before any file is changed. A refusal that changed no file removes that intent; a successful application records its outcome. Retry with the same key: a success is replayed and a live refusal retried. A call that reaches its limit or is cancelled after it began, or is abandoned since it did not stop in time, has an indeterminate outcome, and its failure says so: apply again with the same key. After a crash, an in_progress replay means the application may have changed files; it does not claim that any intended file was changed. Records are kept under .graded/commits for 30 days."
    (apply_tool service);
  (* A checkpoint writes a new file under .graded/checkpoints, never over one. *)
  tool ~bounded:(fun params -> List.mem (S.required manage_action params) [Checkpoint; Restore])
    ~submits:(fun params -> S.required manage_action params = Submit)
    ~prompt:(fun params -> List.mem (S.required manage_action params) [Poll; Profile; Cancel; Release])
    ~read_only:false ~destructive:true
    "graded_manage" "Collect tries once to drop hot-theory, proposal and failed-prefix cache roots regardless of the configured memory budget, reports cacheTrim status and removed-root counts, then compacts the heap if cache trimming was not busy and no other caller owns collection. Its compacted field reports whether compaction ran; busy maintenance never waits for another collector. It reports the current live-data sample. pruneCheckpoints with olderThanDays explicitly removes aged generated checkpoint files. Save or restore replayable checkpoints by path, release handles, or submit, poll and cancel background jobs. A checkpoint names the sources it was made against by their content digests and records the commands to replay, never source text or serialized kernel theorems; restoring replays it against the workspace, and a source changed since refuses it with code checkpoint.source_changed. A poll may wait for its job with waitSeconds. A submitted job waits its turn for capacity however long the queue; its polls carry load like every result, so poll with waitSeconds rather than often, and submit fewer jobs while pressure is high."
    (manage_tool service find)] in
  (* Jobs run the bounded research operations other than management. *)
  table := List.filter (fun (name, _) -> name <> "graded_manage") !defined;
  let session = {Mcp_server.tools; load = (fun () -> load service ~owner);
                 finish = (fun () -> end_session service owner)} in
  Research_scheduler.attach service.scheduler owner
    ~admit:(fun () -> Handles.activate_session service.handles pending);
  session

(* The factory transfers a freshly created private authority only after its
   session and every transport callback have been constructed. Static guards
   precede all post-acquisition allocation; cleanup precedes backtrace copying. *)
let standalone ?(before_handoff = ignore) create =
  let service = create () in
  match
    let session = tools service in
    match
      before_handoff session;
      {Research_socket.session; issued = issued service; marker = handle_marker service;
       empty = (fun () -> empty service); close = (fun () -> close service)}
    with
    | owned -> owned
    | exception error ->
        (* The error's backtrace is taken before cleaning up, which records its own. *)
        let backtrace = Printexc.get_raw_backtrace () in
        (match session.finish () with
         | () -> Printexc.raise_with_backtrace error backtrace
         | exception cleanup ->
             if cleanup == Sys.Break then raise_notrace Sys.Break
             else Printexc.raise_with_backtrace error backtrace)
  with
  | owned -> owned
  | exception error ->
      let backtrace = Printexc.get_raw_backtrace () in
      (match close service with
       | () -> Printexc.raise_with_backtrace error backtrace
       | exception cleanup ->
           if cleanup == Sys.Break then raise Sys.Break
           else Printexc.raise_with_backtrace error backtrace)
