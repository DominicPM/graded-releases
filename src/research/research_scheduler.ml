[@@@warning "+4"]

(** Capacity, admission and attempts for bounded research operations, and
    background jobs; see the interface. *)
module J = Graded_wire.Json

let max_jobs = Graded.Domain_budget.jobs

(* The process's attempt and job domains, which every scheduler shares as
   the operations and jobs of the domain budget: an attempt or a job runs
   on an idle one, and a domain is started for it only when none is idle. *)
let attempt_pool = Research_pool.create ~size:Graded.Domain_budget.operations
let job_pool = Research_pool.create ~size:Graded.Domain_budget.jobs

(* Fairness matters only between connections that may want capacity: a
   lone connection may use every slot, and once another has operations
   running or queued, or is attached and had one recently, each has at most
   half of them, so that none holds them all, and one that pauses between
   calls finds half free rather than waiting behind the other's long
   operations. *)
let connection_capacity capacity ~competitors = if competitors = 0 then capacity else max 1 (capacity / 2)

module For_test = struct
  type checkpoint = Queued | Before_admission | Admitted | Retired
    | Pipe_created | Pipe_ready | Worker_taken | Worker_started | Parent_waiting
  let ignore_checkpoint (_ : checkpoint) = ()
  let hook = Domain.DLS.new_key (fun () -> ignore_checkpoint)
  let with_checkpoint callback action =
    let previous = Domain.DLS.get hook in
    match (Domain.DLS.set hook callback; action ()) with
    | value -> Domain.DLS.set hook previous; value
    | exception error -> Domain.DLS.set hook previous; raise_notrace error
  let attempt_domains () = Research_pool.usage attempt_pool
  let job_domains () = Research_pool.usage job_pool
end

type position = Unlinked | Waiting | Running
type operation_progress = Quiet | Reporting of (unit -> J.t) | Closed

(* Whether an operation has been admitted, and if so how many seconds after
   its submission. *)
type admission = Awaiting_place | Admitted of float

(* What an owner has under way: its operations queued and running, and its
   abandoned operations still running. One record per live owner, shared by
   its operations, so that queuing, admission, retirement and abandonment
   change counters in place. Guarded by the scheduler's lock. *)
type tally = {mutable queued : int; mutable running : int; mutable abandoned : int}

let tally () = {queued = 0; running = 0; abandoned = 0}

(* A bounded operation from its submission to its end: queued until admitted,
   then running. *)
type operation = {
  owner : Research_owner.t;
  tool : string;
  steps : int;
  job : bool;  (* Whether its limit counts from admission rather than submission. *)
  seconds : float;  (* Its limit. *)
  grace : float;  (* How long it is given to stop once told to. *)
  submitted : float;  (* When it was submitted, on the scheduler's clock. *)
  clock : unit -> float;  (* The scheduler's clock. *)
  mutable admission : admission;  (* Guarded by the scheduler's lock. *)
  mutable notify : unit -> unit;
  progress : operation_progress Atomic.t;
  account : account;
  mutable previous : operation option;
  mutable next : operation option;
  mutable link : operation option;  (* Allocated before publication; never changed afterwards. *)
  mutable position : position;
  mutable checkpoint : For_test.checkpoint -> unit;
  mutable failed : bool;
  mutable error : exn;
  mutable tally : tally;  (* Its owner's, once queued. *)
}

(* What an operation has waited for, other than capacity, of each kind of
   wait. Several waits may be under way at once, as a load checks theories
   in parallel, so the time the operation waited is the time some wait was
   under way, not the sum of the waits. Guarded by [lock]. *)
and account = {
  lock : Mutex.t;
  mutable waiting : (string * wait * string * Deadline.timer) list;
      (* The waits under way: for the theory lock, under the key [""], for
         another load's check of a theory, or for a processor to check a
         theory, under its name; each with its kind, what it waits for and
         since when. *)
  processor : span;  (* Waits for processors. *)
  work : span;  (* Waits for other work. *)
  mutable by_reason : ((wait * string) * float) list;  (* Seconds spent in each wait that has ended, by what it waited for. *)
}

and span = {
  mutable waited : float;  (* Seconds in which some wait of the kind was under way, those still under way aside. *)
  mutable since : Deadline.timer option;  (* When the waits of the kind under way began, as one. *)
}

(* Whether a wait is for a processor, a theory queued in the theory pool, or
   for other work. *)
and wait = Processor | Work

let new_account () =
  {lock = Mutex.create (); waiting = []; processor = {waited = 0.; since = None}; work = {waited = 0.; since = None};
   by_reason = []}

(* Intrusive ownership links allow retirement without allocating replacement
   list prefixes. The self-link is prepared before the node is observable. *)
type chain = {mutable first : operation option; mutable last : operation option; mutable count : int}
let chain () = {first = None; last = None; count = 0}
let entries chain =
  let rec collect cursor reversed = match cursor with
    | None -> List.rev reversed
    | Some operation -> collect operation.next (operation :: reversed) in
  collect chain.first []
(* Linking and unlinking keep the owner's tally of what it has queued and
   running, which allocates nothing. *)
let tally_change operation change = match operation.position with
  | Waiting -> operation.tally.queued <- operation.tally.queued + change
  | Running -> operation.tally.running <- operation.tally.running + change
  | Unlinked -> ()
let append chain position operation =
  operation.previous <- chain.last;
  operation.next <- None;
  (match chain.last with None -> chain.first <- operation.link | Some last -> last.next <- operation.link);
  chain.last <- operation.link;
  chain.count <- chain.count + 1;
  operation.position <- position;
  tally_change operation 1
let prepend chain position operation =
  operation.next <- chain.first;
  operation.previous <- None;
  (match chain.first with None -> chain.last <- operation.link | Some first -> first.previous <- operation.link);
  chain.first <- operation.link;
  chain.count <- chain.count + 1;
  operation.position <- position;
  tally_change operation 1
let unlink chain operation =
  (match operation.previous with None -> chain.first <- operation.next | Some previous -> previous.next <- operation.next);
  (match operation.next with None -> chain.last <- operation.previous | Some next -> next.previous <- operation.previous);
  chain.count <- chain.count - 1;
  tally_change operation (-1);
  operation.previous <- None;
  operation.next <- None;
  operation.position <- Unlinked

(* When an attached connection was last present: when it attached, or when
   its latest operation ended. A float-only record, so that setting it
   allocates nothing. *)
type presence = { mutable last : float }

(* How long an attached connection with nothing under way still competes
   for capacity: long enough for an agent to read a result and send its next
   call, short enough that a connection left open and idle, as an editor's
   or a finished agent's, does not halve another's capacity for long. *)
let idle_seconds = 120.

type t = {
  grace : float;
  capacity : int;
  step_capacity : int;
  clock : unit -> float;  (* The seconds on which waits and runs are accounted. *)
  lock : Mutex.t;
  mutable active : int;
  mutable reserved : int;
  mutable owners : (Research_owner.t, tally) Hashtbl.t;  (* By owner: what it has under way, while it is live. *)
  mutable jobs : int;
  queue : chain;  (* In order of submission. *)
  running : chain;
  mutable admissions : int;
  mutable served : (Research_owner.t, int) Hashtbl.t;  (* By owner: when it last had an operation admitted. *)
  mutable attached : (Research_owner.t, presence) Hashtbl.t;  (* The owners whose connections are open. *)
  durations : (string, float list) Hashtbl.t;
      (* By tool: how long its latest operations ran once admitted, newest
         first, at most [remembered] of them. *)
  history : string option;  (* The file the durations persist in. *)
  mutable unsaved : bool;  (* Whether durations were recorded since they were last saved. *)
  mutable saved : Deadline.timer option;  (* When they were last saved. *)
  mutable saving : bool;  (* Whether a save is under way. *)
}

(* Seconds since an operation was submitted, on the scheduler's clock. *)
let since_submission (operation : operation) = operation.clock () -. operation.submitted

(* Enough for a median to pass over an outlier, few enough that it follows
   a change of work, such as from experiments to prepares, within minutes. *)
let remembered = 16

(* How long an operation of a tool none of whose operations has ended is
   taken to run, in seconds: what such operations commonly take, erring
   long, so that an estimate of a wait is not too short before the tool has
   a history. A tool not named here is taken to run a call's default
   limit. *)
let priors = ["graded_commit", 120.; "graded_compare", 40.; "graded_compose", 20.; "graded_context", 30.;
              "graded_experiment", 20.; "graded_formulate", 10.; "graded_inspect", 5.; "graded_materialize", 10.]

let prior tool = Option.value ~default:(float_of_int Research_budget.default_seconds) (List.assoc_opt tool priors)

(* The history file is small: [remembered] durations, in milliseconds, of
   each of a handful of tools. *)
let history_bytes = 64 * 1024

let history_json durations =
  J.Object ["durations", J.Object (List.map (fun (tool, latest) ->
      tool, J.Array (List.map (fun seconds -> J.integer (int_of_float (Float.round (seconds *. 1000.)))) latest))
      (List.sort compare durations))]

(* The durations a history file records, or none when it is missing,
   unreadable or malformed: the history only refines the priors. *)
let read_history path =
  let durations = Hashtbl.create 8 in
  (try
     if (Unix.stat path).st_size <= history_bytes then
       let text = In_channel.with_open_bin path In_channel.input_all in
       List.iter (fun (tool, latest) ->
           let latest = List.filter_map (fun value ->
               let milliseconds = J.as_integer value in
               if milliseconds >= 0 then Some (float_of_int milliseconds /. 1000.) else None) (J.as_array latest) in
           Hashtbl.replace durations tool (List.filteri (fun index _ -> index < remembered) latest))
         (J.as_object (J.member "durations" (J.parse ~max_bytes:history_bytes text)))
   with exn when not (Graded.Control_exception.is_control exn) -> Hashtbl.reset durations);
  durations

let create ?clock ?history ~grace ~capacity () =
  if capacity < 1 then invalid_arg "research scheduler capacity must be positive";
  if capacity > Graded.Domain_budget.operations then
    invalid_arg (Printf.sprintf "research scheduler capacity is at most %d, the operations the domain budget allows"
                   Graded.Domain_budget.operations);
  let clock = match clock with
    | Some clock -> clock
    | None -> let origin = Deadline.start () in fun () -> Deadline.elapsed origin in
  {grace; capacity; step_capacity = capacity * Research_budget.max_steps; clock;
   lock = Mutex.create (); active = 0; reserved = 0; owners = Hashtbl.create 4; jobs = 0;
   queue = chain (); running = chain (); admissions = 0; served = Hashtbl.create 4; attached = Hashtbl.create 4;
   durations = (match history with Some path -> read_history path | None -> Hashtbl.create 8);
   history; unsaved = false; saved = None; saving = false}
let grace scheduler = scheduler.grace

(* An operation of [seconds] is given a grace that grows with its limit, a
   hundredth of it beyond the scheduler's, within half a minute, as a long
   job's work may take longer to reach a point where it observes its stop;
   never less than the scheduler's. *)
let grace_for scheduler seconds = Float.max scheduler.grace (Float.min 30. (scheduler.grace +. 0.01 *. seconds))

let locked scheduler action = Mutex.protect scheduler.lock action
let failure ?retryable code message =
  Tool_failure.Failed (Tool_failure.make ?retryable code message)

(* A domain the runtime cannot start, as when the process has reached its
   limit, refuses the work it was for rather than failing it. *)
let take pool =
  try Research_pool.take pool with exn when not (Graded.Control_exception.is_control exn) ->
    raise (failure ~retryable:true Capacity (Printf.sprintf
      "the server cannot start another domain for this work (%s); retry once other operations or jobs end"
      (Printexc.to_string exn)))

let release_domains () =
  Fun.protect ~finally:(fun () -> Research_pool.release job_pool) (fun () -> Research_pool.release attempt_pool)

let tally_of scheduler owner = Hashtbl.find_opt scheduler.owners owner

let running_of scheduler owner = match tally_of scheduler owner with Some tally -> tally.running | None -> 0

let abandoned_of scheduler owner = match tally_of scheduler owner with Some tally -> tally.abandoned | None -> 0

let abandoned_total scheduler = Hashtbl.fold (fun _ tally total -> total + tally.abandoned) scheduler.owners 0

(* The owners other than this one that have operations running or queued,
   or are attached and were active in the last [idle_seconds], which
   compete with it for capacity. The caller holds the lock. *)
let competitors scheduler owner =
  let wants other tally = other <> owner && tally.queued + tally.running > 0 in
  let wanting = Hashtbl.fold (fun other tally count -> if wants other tally then count + 1 else count) scheduler.owners 0 in
  let now = scheduler.clock () in
  Hashtbl.fold (fun other presence count ->
      if other = owner || Option.fold ~none:false ~some:(wants other) (tally_of scheduler other)
         || now -. presence.last >= idle_seconds then count
      else count + 1) scheduler.attached wanting

(* The operations an owner may run at once now. The caller holds the lock. *)
let share_of scheduler owner = connection_capacity scheduler.capacity ~competitors:(competitors scheduler owner)

(* An owner's abandoned operation still running, or one ending. The caller
   holds the lock. *)
let count_abandoned operation change =
  operation.tally.abandoned <- operation.tally.abandoned + change

let owner_live scheduler owner =
  Hashtbl.mem scheduler.attached owner
  || match tally_of scheduler owner with
     | Some tally -> tally.queued + tally.running + tally.abandoned > 0
     | None -> false

(* Whether an owner may have another operation admitted: while what it runs,
   its abandoned operations still running among them, is less than its share,
   and always when it runs nothing live, so that its runaways slow it down
   without shutting it out. The caller holds the lock. *)
let within_share scheduler owner =
  let running = running_of scheduler owner in
  running = 0 || running + abandoned_of scheduler owner < share_of scheduler owner

(* When an owner last had an operation admitted, or [-1] if never. *)
let rank scheduler owner = Option.value ~default:(-1) (Hashtbl.find_opt scheduler.served owner)

(* The order in which queued operations will be admitted: each time, the
   earliest operation of the owner served least recently, so that owners take
   turns and each owner's operations keep their order. An owner once served
   is served least recently of all, so the owners take their turns in rounds,
   in the order of when they were last served and then of their earliest
   operation. The caller holds the lock. *)
let admission_order scheduler =
  let groups = Hashtbl.create 8 and owners = ref [] and position = ref 0 in
  let rec group = function
    | None -> ()
    | Some operation ->
        (match Hashtbl.find_opt groups operation.owner with
         | Some members -> members := operation :: !members
         | None ->
             Hashtbl.add groups operation.owner (ref [operation]);
             owners := (rank scheduler operation.owner, !position, operation.owner) :: !owners);
        incr position;
        group operation.next in
  group scheduler.queue.first;
  let rec rounds = function
    | [] -> []
    | turns -> List.map List.hd turns @ rounds (List.filter_map (function _ :: (_ :: _ as rest) -> Some rest | _ -> None) turns) in
  rounds (List.map (fun (_, _, owner) -> List.rev !(Hashtbl.find groups owner)) (List.sort compare !owners))

(* The first operation in admission order whose owner is within its share:
   the earliest operation of the first such owner in turn. The caller holds
   the lock. *)
let next_admission scheduler =
  let rec scan best seen = function
    | None -> best
    | Some operation when List.mem operation.owner seen -> scan best seen operation.next
    | Some operation ->
        let seen = operation.owner :: seen in
        let best = match best with
          | Some best when rank scheduler best.owner <= rank scheduler operation.owner -> Some best
          | _ when within_share scheduler operation.owner -> Some operation
          | _ -> best in
        scan best seen operation.next in
  scan None [] scheduler.queue.first

let retire_locked scheduler operation =
  (* All source-bearing callbacks and ownership disappear before any optional
     checkpoint, statistics, history allocation or waking another operation. *)
  Atomic.set operation.progress Closed;
  operation.notify <- ignore;
  operation.checkpoint <- For_test.ignore_checkpoint;
  match operation.position with
  | Unlinked -> ()
  | Waiting -> unlink scheduler.queue operation
  | Running ->
      unlink scheduler.running operation;
      scheduler.active <- scheduler.active - 1;
      scheduler.reserved <- scheduler.reserved - operation.steps

(* Admit queued operations while there is capacity, in admission order,
   passing over those of a connection already running its share. A place is
   free while the operations running and the abandoned ones still running
   are fewer than the capacity, since an abandoned operation holds its domain
   until it ends, however long after its caller was answered; and always
   while none runs, so that runaways slow the workspace down without
   shutting it out. The domain budget keeps room for the abandoned
   operations it tolerates beyond the operations' own. The caller holds the
   lock. *)
let rec admit_ready scheduler =
  if scheduler.active = 0 || scheduler.active + abandoned_total scheduler < scheduler.capacity then
    match next_admission scheduler with
    | Some next when scheduler.reserved + next.steps <= scheduler.step_capacity ->
        (match
           let served = Hashtbl.copy scheduler.served in
           Hashtbl.filter_map_inplace (fun owner rank -> if owner_live scheduler owner then Some rank else None) served;
           Hashtbl.replace served next.owner (scheduler.admissions + 1);
           let admitted = Admitted (since_submission next) in
           next.checkpoint For_test.Before_admission;
           (* Only preallocated links, counters and metadata are published. *)
           unlink scheduler.queue next;
           prepend scheduler.running Running next;
           scheduler.active <- scheduler.active + 1;
           scheduler.reserved <- scheduler.reserved + next.steps;
           scheduler.admissions <- scheduler.admissions + 1;
           scheduler.served <- served;
           next.admission <- admitted;
           next.checkpoint For_test.Admitted;
           next.notify ()
         with
         | () -> ()
         | exception error ->
             next.error <- error;
             next.failed <- true;
             retire_locked scheduler next;
             if error == Sys.Break then raise_notrace error);
        admit_ready scheduler
    | _ -> ()

(* How long an admitted operation has run. *)
let running_time operation = match operation.admission with
  | Admitted admitted -> Float.max 0. (since_submission operation -. admitted)
  | Awaiting_place -> 0.

(* How long an operation waited for a place, or has waited while it still waits. *)
let queued_time operation = match operation.admission with
  | Admitted admitted -> admitted
  | Awaiting_place -> since_submission operation

(* The caller holds the lock. *)
let observe_locked scheduler ~tool seconds =
  let latest = Option.value ~default:[] (Hashtbl.find_opt scheduler.durations tool) in
  Hashtbl.replace scheduler.durations tool (List.filteri (fun index _ -> index < remembered) (seconds :: latest));
  scheduler.unsaved <- true

(* Durations are saved at most this often, in seconds, so that a burst of
   short operations does not write the file for each. *)
let save_interval = 10.

(* Save the durations if some were recorded since the last save and that
   was long enough ago, writing a temporary file beside the history and
   renaming it into place, outside the lock. A failure to save is reported
   and otherwise ignored: the history only refines the priors. *)
let save_history scheduler = match scheduler.history with
  | None -> ()
  | Some path ->
      let due = locked scheduler (fun () ->
          if scheduler.unsaved && not scheduler.saving
             && Option.fold ~none:true ~some:(fun saved -> Deadline.elapsed saved >= save_interval) scheduler.saved then (
            scheduler.unsaved <- false;
            scheduler.saving <- true;
            scheduler.saved <- Some (Deadline.start ());
            Some (Hashtbl.fold (fun tool latest durations -> (tool, latest) :: durations) scheduler.durations []))
          else None) in
      Option.iter (fun durations ->
          Fun.protect ~finally:(fun () -> locked scheduler (fun () -> scheduler.saving <- false)) (fun () ->
              try
                let text = J.encode (history_json durations) in
                let temporary, channel = Filename.open_temp_file ~temp_dir:(Filename.dirname path) ~mode:[Open_binary]
                    (Filename.basename path) ".tmp" in
                (match output_string channel text; close_out channel; Unix.rename temporary path with
                 | () -> ()
                 | exception exn -> close_out_noerr channel; (try Sys.remove temporary with Sys_error _ -> ()); raise exn)
              with exn when not (Graded.Control_exception.is_control exn) ->
                Graded.Stderr_line.print (Printf.sprintf "graded_mcp: cannot save research tool durations to %s: %s"
                                            path (Printexc.to_string exn))))
        due

let observe scheduler ~tool ~seconds =
  locked scheduler (fun () -> observe_locked scheduler ~tool seconds);
  save_history scheduler

(* How long an operation of the tool typically runs: the median of its
   latest, or its prior while none has ended. The caller holds the lock. *)
let typical scheduler tool = match Hashtbl.find_opt scheduler.durations tool with
  | None | Some [] -> prior tool
  | Some latest -> List.nth (List.sort Float.compare latest) (List.length latest / 2)

(* How much longer a running operation will hold its place: what its tool
   typically takes beyond what it has run, but at least half as long again
   as it has run, so that one past its tool's typical time is not taken to
   end at once; and at most until its limit and grace have passed, when it
   stops or is abandoned. The caller holds the lock. *)
let remaining scheduler operation =
  let ran = running_time operation in
  let queued = match operation.admission with
    | Admitted admitted when not operation.job -> admitted
    | Admitted _ | Awaiting_place -> 0. in
  let expected = Float.max (typical scheduler operation.tool -. ran) (ran /. 2.) in
  Float.max 0. (Float.min expected (operation.seconds -. queued +. operation.grace -. ran))

(* When the first of [places] places will be free for an operation queued
   behind [work], the seconds each operation ahead of it will take, in turn:
   each place is held for its [busy] time, the longest first beyond as many
   places as there are, and takes the next work as soon as it is free. *)
let first_free ~places ~busy work =
  let busy = List.sort Float.compare busy in
  let held = List.length busy in
  let free = if held >= places then List.filteri (fun index _ -> index >= held - places) busy
    else List.init (places - held) (fun _ -> 0.) @ busy in
  let free = List.fold_left (fun free seconds -> match free with
      | earliest :: rest -> List.merge Float.compare [earliest +. seconds] rest
      | [] -> free) free work in
  match free with earliest :: _ -> earliest | [] -> 0.

(* How long an operation of [owner] behind the queued operations [ahead]
   will wait to be admitted: until both a place of the workspace and one of
   the owner's share are free for it. The workspace's places are those the
   abandoned operations leave, and the owner's are its share less its
   abandoned operations, at least one; the running operations hold them for
   what they have left, and those ahead of it take them in turn, each for
   its tool's typical time. It is an estimate: an operation may run longer
   or shorter than its tool's latest. The caller holds the lock. *)
let estimated_wait scheduler ~owner ahead =
  let running = entries scheduler.running and own operation = operation.owner = owner in
  let typicals = List.map (fun operation -> typical scheduler operation.tool) in
  let busy = List.map (remaining scheduler) in
  let workspace = first_free ~places:(max 1 (scheduler.capacity - abandoned_total scheduler))
      ~busy:(busy running) (typicals ahead) in
  let connection = first_free ~places:(max 1 (share_of scheduler owner - abandoned_of scheduler owner))
      ~busy:(busy (List.filter own running)) (typicals (List.filter own ahead)) in
  Float.max workspace connection

(* Departed owners have no scheduling history once their last operation
   leaves; otherwise reconnects grow both this table and admission copies. *)
let forget_idle scheduler owner =
  if not (owner_live scheduler owner) then (
    Hashtbl.remove scheduler.served owner;
    Hashtbl.remove scheduler.owners owner)

let attach ?(admit = fun () -> ()) scheduler owner = locked scheduler (fun () ->
    (* The replacement and its new bucket exist before admitting another
       owner. No allocation follows a successful external publication. *)
    let attached = Hashtbl.copy scheduler.attached in
    Hashtbl.replace attached owner {last = scheduler.clock ()};
    admit ();
    scheduler.attached <- attached)

(* Another connection's share may grow once this one has gone. *)
let detach scheduler owner = locked scheduler (fun () ->
    Hashtbl.remove scheduler.attached owner;
    forget_idle scheduler owner;
    admit_ready scheduler)

let prefer primary cleanup = if cleanup == Sys.Break then cleanup else primary

(* An operation leaves the queue, or gives up its capacity. Queued
   operations wait to be woken by admission, so the operations its departure
   lets in are admitted even when what follows its retirement fails. *)
let withdraw scheduler operation =
  (* The stack guard and callbacks are installed before publication. This
     entry point creates no fresh lock callback while it owns an operation. *)
  Mutex.lock scheduler.lock;
  let linked = operation.position <> Unlinked in
  match
    let admitted = operation.position = Running in
    let checkpoint = operation.checkpoint in
    retire_locked scheduler operation;
    if linked then (
      checkpoint For_test.Retired;
      Option.iter (fun presence -> presence.last <- scheduler.clock ()) (Hashtbl.find_opt scheduler.attached operation.owner);
      if admitted then observe_locked scheduler ~tool:operation.tool (running_time operation);
      forget_idle scheduler operation.owner;
      admit_ready scheduler)
  with
  | () -> Mutex.unlock scheduler.lock
  | exception error ->
      let error = if not linked then error else
          match forget_idle scheduler operation.owner; admit_ready scheduler with
          | () -> error | exception failure -> prefer error failure in
      Mutex.unlock scheduler.lock; raise_notrace error

(* What an operation waits for now, other than capacity. *)
let waits_now operation =
  Mutex.protect operation.account.lock (fun () -> List.map (fun (_, _, description, _) -> description) operation.account.waiting)

(* What the scheduler's lock guards of an operation, read under it; what it
   waits for and its progress, which take locks of their own and can be
   large, are read from it afterwards, outside the scheduler's lock. *)
(* What an unfinished job is doing, as its polls report it. *)
module State = struct
  type t = Queued | Running | Stopping | Abandoned

  let name = function Queued -> "queued" | Running -> "running" | Stopping -> "stopping" | Abandoned -> "abandoned"
end

type sighting = { operation : operation; own : bool; position : int option; queued : bool; waited : float }

let sight ~owner position operation =
  {operation; own = operation.owner = owner; position; waited = queued_time operation;
   queued = (match operation.admission with Admitted _ -> false | Awaiting_place -> true)}

let describe_operation {operation; own; position; queued; waited} =
  J.Object (["tool", J.String operation.tool; "own", J.Bool own;
             "state", J.String (State.name (if queued then State.Queued else State.Running))]
            @ (match position with Some position -> ["position", J.integer position] | None -> [])
            @ ["waitedSeconds", J.integer (int_of_float waited)]
            @ (match waits_now operation with
               | [] -> []
               | waits -> ["waitingFor", J.Array (List.map (fun wait -> J.String wait) waits)])
            @ (if own then ["progress", (match Atomic.get operation.progress with Reporting report -> report () | Quiet | Closed -> J.Null)] else []))

type load = {
  capacity : int;
  active : int;
  queued : int;
  share : int;
  own_running : int;
  own_queued : int;
  own_abandoned : int;
  abandoned : int;
  waits : string list;
  estimated_wait : float;
}

let load scheduler ~owner =
  let load, running = locked scheduler (fun () ->
      let own_queued = match tally_of scheduler owner with Some tally -> tally.queued | None -> 0 in
      {capacity = scheduler.capacity; active = scheduler.active; queued = scheduler.queue.count;
       share = share_of scheduler owner; own_running = running_of scheduler owner; own_queued;
       own_abandoned = abandoned_of scheduler owner; abandoned = abandoned_total scheduler; waits = [];
       estimated_wait = estimated_wait scheduler ~owner (entries scheduler.queue)},
      entries scheduler.running) in
  {load with waits = List.concat_map waits_now running}

let status scheduler ~owner =
  let summary, typical_seconds, sightings = locked scheduler (fun () ->
      let order = admission_order scheduler in
      let typical_seconds = List.sort compare (Hashtbl.fold (fun tool _ typicals ->
          (tool, J.integer (int_of_float (Float.round (typical scheduler tool)))) :: typicals) scheduler.durations []) in
      ["operationCapacity", J.integer scheduler.capacity;
       "stepCapacity", J.integer scheduler.step_capacity;
       "activeOperations", J.integer scheduler.active; "queuedOperations", J.integer scheduler.queue.count;
       "connectionCapacity", J.integer (share_of scheduler owner);
       "reservedSteps", J.integer scheduler.reserved; "abandonedOperations", J.integer (abandoned_of scheduler owner);
       "workspaceAbandonedOperations", J.integer (abandoned_total scheduler)],
      typical_seconds,
      List.map (sight ~owner None) (List.rev (entries scheduler.running))
      @ List.mapi (fun index operation -> sight ~owner (Some (index + 1)) operation) order) in
  summary
  @ ["operations", J.Array (List.filter_map (fun sighting ->
        if sighting.own then Some (describe_operation sighting) else None) sightings);
     "workspaceOperations", J.Array (List.map describe_operation sightings);
     "typicalSeconds", J.Object typical_seconds]

let idle scheduler = locked scheduler (fun () ->
    scheduler.active = 0 && scheduler.jobs = 0
    && Hashtbl.fold (fun _ (tally : tally) idle -> idle && tally.queued + tally.running + tally.abandoned = 0) scheduler.owners true)

let available scheduler = locked scheduler (fun () -> abandoned_total scheduler < Graded.Domain_budget.abandoned)

type attempt = { scope : Research_attempt.t; stop : bool Atomic.t; operation : operation }

let stopping attempt = Atomic.get attempt.stop
let abandoned attempt = Research_attempt.abandoned attempt.scope

(* How a job ended: the terminal status it reached, decided once, when its
   result is published, from the result itself. *)
type outcome = Unfinished | Completed of J.t | Failed of J.t | Cancelled of J.t

(* The status a job's outcome reports. *)
let status_name = function
  | Unfinished -> "running" | Completed _ -> "completed" | Failed _ -> "failed" | Cancelled _ -> "cancelled"

(* What a job's work is doing: running outside any operation, with the
   times of the last operation it completed, or in the operation it
   submitted [queued_at] seconds after the job's own submission, queued for
   a place or admitted as the attempt. *)
type activity =
  | Working of (string * J.t) list
  | Queued_operation of {operation : operation; queued_at : float}
  | Admitted_operation of {operation : operation; queued_at : float; attempt : attempt}

(* A background job: its work runs on a pooled domain, and its polls read
   its outcome, or while it runs, its activity and progress. *)
type job = {
  scheduler : t;
  cancelled : bool Atomic.t;
  outcome : outcome Atomic.t;
  mutable worker : Research_pool.worker option;  (* Guarded by the scheduler's lock. *)
  progress : operation_progress Atomic.t;
  activity : activity Atomic.t;
  started : Deadline.timer;
  ended : float option Atomic.t;  (* Seconds after [started]. *)
  watch : Mutex.t;
  mutable watchers : Unix.file_descr list;  (* Guarded by [watch]. *)
}

let set_progress attempt report =
  let progress = attempt.operation.progress in
  let value = Reporting report in
  let rec install () = match Atomic.get progress with
    | Closed -> raise Graded.Search_control.Cancelled
    | (Quiet | Reporting _) as previous ->
        if not (Atomic.compare_and_set progress previous value) then install () in
  install ()

let span account = function Processor -> account.processor | Work -> account.work

(* A wait of [seconds] for [reason], its kind and what it waited for, has
   ended. The caller holds the account's lock. *)
let credit account reason seconds =
  account.by_reason <- (reason, seconds +. Option.value ~default:0. (List.assoc_opt reason account.by_reason))
                       :: List.remove_assoc reason account.by_reason

(* The wait under [key], if any, ends. The caller holds the account's lock. *)
let end_wait account ~key =
  Option.iter (fun (_, kind, description, since) ->
      credit account (kind, description) (Deadline.elapsed since);
      account.waiting <- List.filter (fun (other, _, _, _) -> other <> key) account.waiting;
      if not (List.exists (fun (_, other, _, _) -> other = kind) account.waiting) then (
        let span = span account kind in
        Option.iter (fun began -> span.waited <- span.waited +. Deadline.elapsed began; span.since <- None) span.since))
    (List.find_opt (fun (other, _, _, _) -> other = key) account.waiting)

let waiting_for attempt ~key kind description =
  let account = attempt.operation.account in
  Mutex.protect account.lock (fun () ->
      (* A wait begun under the key of one under way replaces it. *)
      end_wait account ~key;
      account.waiting <- (key, kind, description, Deadline.start ()) :: account.waiting;
      let span = span account kind in
      if Option.is_none span.since then span.since <- Some (Deadline.start ()))

let stopped_waiting attempt ~key =
  let account = attempt.operation.account in
  Mutex.protect account.lock (fun () -> end_wait account ~key)

let waiting attempt = waits_now attempt.operation

(* Some of the waits under way, longest first, as a timeout's message names them. *)
let describe_waits waits =
  let shown = List.filteri (fun index _ -> index < 3) waits in
  let more = List.length waits - List.length shown in
  String.concat ", " shown ^ (if more > 0 then Printf.sprintf " and %d more" more else "")

(* How much of an operation's time went to waiting, for a timeout's message:
   for capacity, unless it is a job's, whose limit counts from admission;
   then, for each kind of wait, for the time some wait of the kind was under
   way, and the wait of the kind that took longest; and the waits still
   under way. A theory queued for a processor waits in the theory pool,
   behind other work, not on other work: an operation that spent its limit
   there is told so apart from one blocked on other loads' checks. *)
let waits operation =
  let capacity = if operation.job then 0. else queued_time operation in
  let account = operation.account in
  let kinds, now = Mutex.protect account.lock (fun () ->
      let totals = List.fold_left (fun totals (_, kind, description, since) ->
          let reason = kind, description in
          (reason, Deadline.elapsed since +. Option.value ~default:0. (List.assoc_opt reason totals))
          :: List.remove_assoc reason totals) account.by_reason account.waiting in
      let summary kind =
        let span = span account kind in
        let waited = span.waited +. (match span.since with Some since -> Deadline.elapsed since | None -> 0.) in
        let longest = List.fold_left (fun best ((other, description), seconds) ->
            if other <> kind then best else match best with
              | Some (_, most) when most >= seconds -> best
              | Some _ | None -> Some (description, seconds)) None totals in
        waited, longest in
      let now = List.sort (fun (_, _, _, a) (_, _, _, b) -> Float.compare (Deadline.elapsed b) (Deadline.elapsed a)) account.waiting in
      [summary Processor, "with checks queued for a processor"; summary Work, "blocked on other work"],
      List.map (fun (_, _, description, _) -> description) now) in
  let spent ((waited, longest), what) =
    if waited < 0.1 then [] else
      [Printf.sprintf "%.1f s %s%s" waited what (match longest with
           | Some (description, seconds) -> Printf.sprintf ", the longest wait %.1f s for %s" seconds description
           | None -> "")] in
  let parts = (if capacity >= 0.1 then [Printf.sprintf "%.1f s waiting for capacity" capacity] else [])
              @ List.concat_map spent kinds
              @ (if now = [] then [] else ["now waiting for " ^ describe_waits now]) in
  if parts = [] then "" else " (" ^ String.concat "; " parts ^ ")"

let heartbeat_interval = 5.

(* Descriptor ownership exists before [Unix.pipe]. Raw descriptors are
   covered by the stack guard until both optional wrappers are published. *)
type wake_pipe = {lock : Mutex.t; mutable reader : Unix.file_descr option;
                  mutable writer : Unix.file_descr option; mutable published : bool;
                  mutable caller_writer : bool}

let close_end pipe reader =
  Mutex.lock pipe.lock;
  match
    let owned = if reader then pipe.reader else pipe.writer in
    (if reader then pipe.reader <- None else pipe.writer <- None);
    match owned with None -> () | Some descriptor ->
      (try Unix.close descriptor with Unix.Unix_error _ -> ())
  with
  | () -> Mutex.unlock pipe.lock
  | exception error -> Mutex.unlock pipe.lock; raise_notrace error

let notify_pipe pipe =
  Mutex.lock pipe.lock;
  match
    (match pipe.reader, pipe.writer with
     | Some _, Some writer ->
         (try ignore (Unix.write_substring writer "x" 0 1) with Unix.Unix_error _ -> ())
     | _ -> ())
  with
  | () -> Mutex.unlock pipe.lock
  | exception error -> Mutex.unlock pipe.lock; raise_notrace error

let close_raw descriptor = try Unix.close descriptor with Unix.Unix_error _ -> ()

let cleanup_pipe pipe reader writer =
  match (if pipe.published then close_end pipe true else close_raw reader) with
  | () ->
      if not pipe.published then close_raw writer
      else if pipe.caller_writer then close_end pipe false
  | exception error ->
      let error = match
          if not pipe.published then close_raw writer
          else if pipe.caller_writer then close_end pipe false
        with
        | () -> error | exception failure -> prefer error failure in
      raise_notrace error

let with_pipe checkpoint action =
  let pipe = {lock = Mutex.create (); reader = None; writer = None; published = false; caller_writer = true} in
  match Unix.pipe ~cloexec:true () with
  | reader, writer ->
      (* This frame precedes every allocation after native acquisition. *)
      (match
         checkpoint For_test.Pipe_created;
         let read_owned = Some reader and write_owned = Some writer in
         pipe.reader <- read_owned; pipe.writer <- write_owned; pipe.published <- true;
         checkpoint For_test.Pipe_ready;
         action pipe reader
       with
       | value -> cleanup_pipe pipe reader writer; value
       | exception error ->
           let error = match cleanup_pipe pipe reader writer with
             | () -> error | exception failure -> prefer error failure in
           raise_notrace error)

(* The times of a job's operation, submitted [queued_at] seconds after the
   job, in seconds after the job's submission. The caller holds the
   scheduler's lock, which guards the operation's admission. *)
let operation_timing ~queued_at operation =
  let seconds value = J.integer (int_of_float (Float.round value)) in
  match operation.admission with
  | Admitted at ->
      ["queuedSeconds", seconds at; "admittedSeconds", seconds (queued_at +. at);
       "limitSeconds", seconds operation.seconds;
       "deadlineSeconds", seconds (queued_at +. at +. operation.seconds)]
  | Awaiting_place -> ["queuedSeconds", seconds (since_submission operation)]

(* How often a queued operation looks whether it has been cancelled or its
   limit has passed; its admission wakes it at once. *)
let queued_poll = 0.05

let run ?(on_stop = ignore) ?(heartbeat = fun ~admitted:_ ~counted:_ -> ()) ?(complete = ignore) ?job ?(spent = 0.) ?indeterminate
    scheduler ~owner ~tool ~steps ~seconds ~cancelled ~discard work =
  (* What a caller learns of an admitted operation stopped or abandoned
     before it completed. *)
  let stopped, abandoned = match indeterminate with
    | None -> "input handles are preserved", "anything it still produces is discarded; input handles are preserved"
    | Some advice -> "its outcome is indeterminate; " ^ advice, "it may still finish, so its outcome is indeterminate; " ^ advice in
  (* A call's limit counts from its submission, less what it [spent]
     before, and a job's from its admission, since a job waits its turn
     however long the queue. *)
  let reporting = job and job = Option.is_some job in
  let spent = if job then 0. else spent in
  let limit = ref (Deadline.after (float_of_int seconds -. spent)) in
  let grace = grace_for scheduler (float_of_int seconds) in
  let beat = ref (Deadline.after heartbeat_interval) in
  (* The seconds counted towards the limit, on the limit's own clock: none
     while a job waits its turn. *)
  let pulse ~admitted =
    if Deadline.expired !beat then (
      beat := Deadline.after heartbeat_interval;
      let counted = if job && not admitted then 0. else float_of_int seconds -. Deadline.remaining !limit in
      heartbeat ~admitted ~counted) in
  let checkpoint = Domain.DLS.get For_test.hook in
  with_pipe checkpoint (fun pipe wake_read ->
    let notify () = notify_pipe pipe in
    let readable = [wake_read] and drained = Bytes.create 64 and eof = ref false in
    (* The caller's wait for its operation is parked
       ({!Graded.Runtime_memory.parked}): it computes nothing while the operation
       runs on another domain or waits for its place. *)
    let wait until = Graded.Runtime_memory.parked (fun () ->
      let duration = Float.max 0.001 (Float.min queued_poll (Deadline.remaining until)) in
      (* Writer EOF can precede final rollback/completion. It must not turn
         that finite cleanup interval into an always-readable busy loop. *)
      if !eof then Unix.sleepf duration else
      match Unix.select readable [] [] duration with
      | [], _, _ -> ()
      | _ -> (try if Unix.read wake_read drained 0 (Bytes.length drained) = 0 then eof := true
              with Unix.Unix_error _ -> ())
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> ()) in
    let operation = {owner; tool; steps; job; seconds = float_of_int seconds; grace;
                     submitted = scheduler.clock (); clock = scheduler.clock; admission = Awaiting_place;
                     notify; progress = Atomic.make Quiet; account = new_account (); previous = None; next = None;
                     link = None; position = Unlinked; checkpoint; failed = false; error = Exit; tally = tally ()} in
    operation.link <- Some operation;
    let attempt_owned = ref None and worker_owned = ref None and handed = ref false in
    let worker_done = Atomic.make false in
    let outcome = Atomic.make None and stop_notified = ref false in
    let wake () = if not !stop_notified then (stop_notified := true; on_stop ()) in
    (* An attempt whose caller gives up on it while it still runs is
       abandoned: it counts among the abandoned operations until it ends,
       and its domain leaves the pool, to end with it, so that no one waits
       on it. The caller holds the lock. *)
    let abandon_locked attempt =
      if Research_attempt.abandon attempt.scope then (
        count_abandoned operation 1;
        Option.iter Research_pool.retire !worker_owned) in
    let classify_locked () =
      match !attempt_owned with
      | Some attempt when !handed && not (Atomic.get worker_done) ->
          abandon_locked attempt;
          Atomic.set outcome None;
          false
      | Some _ | None -> Atomic.set outcome None; true in
    let stop_worker error =
      match !attempt_owned with
      | None -> error
      | Some attempt ->
          Atomic.set attempt.stop true;
          let join = locked scheduler classify_locked in
          let error = if join then error else
              match wake () with () -> error | exception failure -> prefer error failure in
          let worker = !worker_owned in
          worker_owned := None;
          if join then (match Option.iter Research_pool.await worker with
              | () -> error | exception failure -> prefer error failure)
          else error in
    let fail error =
      let error = stop_worker error in
      let error = match withdraw scheduler operation with
        | () -> error | exception failure -> prefer error failure in
      let error = match !attempt_owned with
        | None -> error | Some attempt -> (match discard attempt.scope with
            | () -> error | exception failure -> prefer error failure) in
      raise_notrace error in
    let execute () =
      locked scheduler (fun () ->
          let abandoned = abandoned_total scheduler in
          if abandoned >= Graded.Domain_budget.abandoned then
            raise (failure ~retryable:true Research_unavailable (Printf.sprintf
              "%d research operations ignored cancellation and are still running, the most the server tolerates; \
               further operations are refused until they end" abandoned));
          (* Prepare the owner's shared tally before either operation or
             worker publication. Queuing, admission, retirement,
             abandonment and finalization only change its counters. *)
          let owners = Hashtbl.copy scheduler.owners in
          Hashtbl.filter_map_inplace (fun owner tally -> if owner_live scheduler owner then Some tally else None) owners;
          let tally = match Hashtbl.find_opt scheduler.owners owner with
            | Some tally -> tally | None -> operation.tally in
          Hashtbl.replace owners owner tally;
          operation.tally <- tally;
          scheduler.owners <- owners;
          append scheduler.queue Waiting operation;
          checkpoint For_test.Queued;
          admit_ready scheduler;
          if operation.failed then raise_notrace operation.error;
          if not job && (match operation.admission with Awaiting_place -> true | Admitted _ -> false) then (
            let rec before = function [] -> [] | next :: rest -> if next == operation then [] else next :: before rest in
            let ahead = before (admission_order scheduler) in
            let wait = estimated_wait scheduler ~owner ahead and duration = typical scheduler tool in
            let limit = float_of_int seconds -. spent in
            if wait +. duration > limit then (
              (* Once the wait has fallen to what leaves the operation its
                 typical time, or to nothing if that is beyond its limit. *)
              let retry_after = max 1 (int_of_float (Float.ceil (wait +. Float.min 0. (duration -. limit)))) in
              raise (Tool_failure.Failed (Tool_failure.make ~retry_after Capacity_saturated (Printf.sprintf
                "%d operations run, %d abandoned ones still run and %d wait ahead of this one for %d places, %d of \
                 them this connection's; at the pace of their tools' latest operations it would wait about %.0f s \
                 for one and then typically run %.0f s, beyond its %d s limit; retry after %d s, batch work into \
                 fewer calls, or submit it with graded_manage submit, whose jobs wait their turn"
                scheduler.active (abandoned_total scheduler) (List.length ahead) scheduler.capacity
                (share_of scheduler owner) wait duration seconds retry_after))))));
      (* Admission happens as other operations end, and wakes the operation;
         until then it only looks whether it should stop waiting. *)
      let admission () = locked scheduler (fun () ->
          if operation.failed then raise_notrace operation.error;
          operation.admission) in
      let rec admitted () = match admission () with
        | Admitted at -> at
        | Awaiting_place ->
            if cancelled () then raise (failure Research_cancelled "operation cancelled while it waited for capacity");
            if not job && Deadline.expired !limit then raise (failure Research_timeout (Printf.sprintf
              "the operation spent its whole %d s limit waiting for capacity behind other operations; \
               poll or cancel them, or submit it as a job, which waits its turn" seconds));
            pulse ~admitted:false; wait (if job then Deadline.after queued_poll else !limit);
            admitted () in
      let admitted_at = admitted () in
      (* A job's limit counts from the moment it was admitted, which its
         polls report, not from when this domain next looked. *)
      if job then limit := Deadline.after (float_of_int seconds -. (since_submission operation -. admitted_at));
      let attempt = {scope = Research_attempt.create (); stop = Atomic.make false; operation} in
      let installed = Some attempt.scope in
      attempt_owned := Some attempt;
      Option.iter (fun job -> match Atomic.get job.activity with
          | Queued_operation {operation = queued; queued_at} when queued == operation ->
              Atomic.set job.activity (Admitted_operation {operation; queued_at; attempt})
          | Queued_operation _ | Admitted_operation _ | Working _ -> ()) reporting;
      (* Terminal control packets exist before taking a domain. No allocator is
         needed to report exhausted worker setup or result construction. *)
      let memory = Some (Error Out_of_memory) and stack = Some (Error Stack_overflow)
      and interrupted = Some (Error Sys.Break) and cancelled_packet = Some (Error Graded.Search_control.Cancelled) in
      let packet error = match error with
        | Out_of_memory -> memory | Stack_overflow -> stack | Sys.Break -> interrupted
        | Graded.Search_control.Cancelled -> cancelled_packet
        | _ -> (try Some (Error error) with
            | Out_of_memory -> memory | Stack_overflow -> stack | Sys.Break -> interrupted) in
      let result = ref memory and previous = ref None and owns_dls = ref false and discarded = ref false in
      let replace error = match !result with
        | Some (Error primary) -> result := packet (prefer primary error)
        | None | Some (Ok _) -> result := packet error in
      let restore () = if !owns_dls then (owns_dls := false; Research_attempt.set_current !previous) in
      let finish_locked () =
        if Research_attempt.abandoned attempt.scope && not !discarded then false
        else (
          let abandoned = Research_attempt.abandoned attempt.scope in
          if abandoned then count_abandoned operation (-1)
          else Atomic.set outcome !result;
          Atomic.set worker_done true;
          (* The place an abandoned operation held is free once it ends. *)
          if abandoned then (forget_idle scheduler operation.owner; admit_ready scheduler);
          true) in
      let rec finish () =
        if not (locked scheduler finish_locked) then (
          discarded := true;
          (match discard attempt.scope with () -> () | exception error -> replace error);
          finish ()) in
      let run_worker () =
        (match
           previous := Research_attempt.current ();
           owns_dls := true;
           Research_attempt.set_current installed;
           checkpoint For_test.Worker_started;
           result := Some (Ok (work attempt))
         with
         | () -> () | exception error -> result := packet error);
        (match restore () with () -> () | exception error -> replace error);
        (match notify () with () -> () | exception error -> replace error);
        (match close_end pipe false with () -> () | exception error -> replace error);
        finish ();
        (* Only a break is raised again, for whoever awaits the worker. *)
        match[@warning "-4"] !result with Some (Error Sys.Break) -> raise_notrace Sys.Break | _ -> () in
      (* The worker's domain receives the work only once the parent owns it;
         until then the parent puts it back unused on any failure. *)
      let worker = take attempt_pool in
      let owned = Some worker in
      (match
         checkpoint For_test.Worker_taken;
         pipe.caller_writer <- false;
         Research_pool.give worker run_worker
       with
       | () -> worker_owned := owned; handed := true
       | exception error ->
           pipe.caller_writer <- true;
           let error = match Research_pool.put_back worker with () -> error | exception failure -> prefer error failure in
           raise_notrace error);
      checkpoint For_test.Parent_waiting;
      let stop_by = ref None and finished = ref None in
      while Option.is_none !finished do
        if Option.is_none !stop_by && (cancelled () || Deadline.expired !limit) then (
          Atomic.set attempt.stop true;
          stop_by := Some (Deadline.after grace);
          wake ());
        let overdue = match !stop_by with Some time -> Deadline.expired time | None -> false in
        locked scheduler (fun () ->
            match Atomic.get outcome with
            | Some result -> finished := Some (Some result)
            | None when overdue -> abandon_locked attempt; finished := Some None
            | None -> ());
        if Option.is_none !finished then (pulse ~admitted:true; wait (Option.value ~default:!limit !stop_by))
      done;
      close_end pipe true;
      match Option.get !finished with
      | Some (Ok value) ->
          let worker = !worker_owned in worker_owned := None;
          Option.iter Research_pool.await worker; value
      | Some (Error Graded.Search_control.Cancelled) when not (cancelled ()) && Deadline.expired !limit ->
          raise (failure Research_timeout (Printf.sprintf "the operation reached its %d s limit%s; %s"
                                             seconds (waits operation) stopped))
      | Some (Error error) -> raise_notrace error
      | None ->
          let code, reason = if cancelled () then Tool_failure.Code.Research_cancelled, "was cancelled"
            else Research_timeout, Printf.sprintf "reached its %d s limit%s" seconds (waits operation) in
          raise (failure code (Printf.sprintf "the operation %s but did not stop within %g s; it was abandoned \
                                             and %s" reason grace abandoned)) in
    (* A job's polls follow the operation from its submission; one that
       fails is left as it ended, stopping or abandoned, until the job
       publishes its failure. *)
    Option.iter (fun job ->
        Atomic.set job.activity (Queued_operation {operation; queued_at = Deadline.elapsed job.started})) reporting;
    match execute () with
    | value ->
        (* The job keeps the operation's times, which its polls report
           after the operation, and after the job, has ended. *)
        Option.iter (fun job ->
            let timing = match Atomic.get job.activity with
              | Queued_operation {queued_at; _} | Admitted_operation {queued_at; _} ->
                  locked scheduler (fun () -> operation_timing ~queued_at operation)
              | Working timing -> timing in
            Atomic.set job.activity (Working timing)) reporting;
        (match withdraw scheduler operation; Option.iter (fun attempt -> complete attempt.scope) !attempt_owned with
         | () ->
             (* The duration withdrawal recorded persists, or a later one's save takes it. *)
             (try save_history scheduler with exn when not (Graded.Control_exception.is_control exn) -> ());
             value
         | exception error -> fail error)
    | exception error -> fail error)

(* The terminal status a published result reached: a failure is the job's
   cancellation exactly when it says so, whenever a cancellation was asked
   for, so a job that timed out before a late cancel stays failed. *)
let outcome_of = function
  | Ok value -> Completed value
  | Error (failure : Tool_failure.t) ->
      let json = Tool_failure.to_json failure in
      if failure.code = Research_cancelled then Cancelled json else Failed json

(* The value a terminal outcome publishes. *)
let payload = function
  | Completed value | Failed value | Cancelled value -> value
  | Unfinished -> J.Null

let job_running job = match Atomic.get job.outcome with
  | Unfinished -> true
  | Completed _ | Failed _ | Cancelled _ -> false

let start_job ?(admit = fun _ -> ()) ?(retain = fun _ -> ()) ?(before_start_commit = fun () -> ()) scheduler work =
  let job = {scheduler; cancelled = Atomic.make false; outcome = Atomic.make Unfinished; worker = None;
             progress = Atomic.make Quiet; activity = Atomic.make (Working []); started = Deadline.start ();
             ended = Atomic.make None; watch = Mutex.create (); watchers = []} in
  (* These small fallback values exist before ownership or work begins. An
     exhausted allocator need not construct a second terminal option. *)
  let terminal_failure code message = outcome_of (Error (Tool_failure.make code message)) in
  let aborted = terminal_failure Research_aborted "the job stopped before producing a result"
  and cancelled = terminal_failure Research_cancelled "operation cancelled; input handles are preserved"
  and unencodable_failure = Tool_failure.make Response_unencodable
                                                     "the completed job result exceeds its retention allowance; ask for less in one job, such as fewer edits in a batch. A job that applied edits did apply them: apply the same token again with the same idempotency key to replay the record of the application" in
  let unencodable = outcome_of (Error unencodable_failure) in
  let exhausted exn = match Tool_failure.of_exception exn with
    | Some value -> outcome_of (Error value)
    | None -> assert false in
  let memory = exhausted Out_of_memory and stack = exhausted Stack_overflow in
  (* Each poll waiting for the job owns a pipe whose writing end it lends
     the job while it waits; a byte wakes it. *)
  let wake_locked () =
    List.iter (fun writer -> try ignore (Unix.write_substring writer "x" 0 1) with Unix.Unix_error _ -> ()) job.watchers in
  (* The outcome is set holding [watch], as {!cancel_job} reads it, so that
     no cancellation is recorded once it is published. Locking allocates
     nothing, as publishing exhausted memory needs. *)
  let publish prepared =
    Atomic.set job.progress Closed;
    Mutex.lock job.watch;
    Atomic.set job.outcome prepared;
    match wake_locked () with
    | () -> Mutex.unlock job.watch
    | exception exn -> Mutex.unlock job.watch; raise exn in
  (* The outcome a result publishes, once its value is known to fit. *)
  let bounded result =
    let prepared = outcome_of result in
    try ignore (J.encoded_size ~max_bytes:(1024 * 1024) (payload prepared)); prepared
    with J.Unencodable _ -> unencodable in
  let recover exn = match exn with
    | Out_of_memory -> publish memory
    | Stack_overflow -> publish stack
    | Graded.Search_control.Cancelled -> publish cancelled
    | Sys.Break -> publish aborted; raise exn
    | _ ->
        (try match Tool_failure.of_exception exn with
         | Some failure ->
             let prepared = bounded (Error failure) in
             (* Refused retention cannot recursively invoke its callback.
                Its error must fit the existing small job reservation. *)
             ignore (J.retained_bytes ~max_bytes:(64 * 1024) (payload prepared));
             publish prepared
         | None -> publish aborted; raise exn
         with
         | Out_of_memory -> publish memory
         | Stack_overflow -> publish stack
         | J.Unencodable _ -> publish unencodable) in
  let counted = ref false and given = ref false in
  let take_owned_locked () = let worker = job.worker in job.worker <- None; worker in
  let take_owned () = locked scheduler take_owned_locked in
  let depart_locked () =
    if !counted then (counted := false; scheduler.jobs <- scheduler.jobs - 1) in
  let depart () =
    (* Timestamp allocation cannot prevent releasing the admission count. *)
    locked scheduler depart_locked;
    let ended = try Some (Deadline.elapsed job.started) with
      | exn when Graded.Control_exception.confined exn -> None in
    Atomic.set job.ended ended in
  let execute () =
    try
      if Atomic.get job.cancelled then raise Graded.Search_control.Cancelled;
      let prepared = bounded (work job) in
      (* No scheduler lock is held: this may atomically resize an owning
         handle's reservation. Only an accepted payload is published. *)
      retain (payload prepared);
      publish prepared
    with exn -> recover exn in
  let run () =
    (* Release the slot before any backtrace capture on the exception path. *)
    match execute () with
    | () -> depart ()
    | exception exn -> depart (); raise exn in
  let reserve () =
    locked scheduler (fun () ->
        if scheduler.jobs >= max_jobs then
          raise (failure ~retryable:true Job_limit
                   (Printf.sprintf "%d jobs are already running; poll or cancel an existing job" max_jobs));
        scheduler.jobs <- scheduler.jobs + 1;
        counted := true);
    (* The parent owns this slot until the work is given to the domain;
       thereafter the work owns departure, even when parent metadata cannot
       commit. Neither admission nor taking a domain holds the scheduler
       lock. *)
    try admit job; take job_pool with exn -> locked scheduler depart_locked; raise exn in
  let abort worker exn =
    Atomic.set job.cancelled true;
    ignore (take_owned ());
    (* No scheduler lock is held while awaiting. Work given finds the job
       cancelled before running any of the caller's. *)
    (if !given then (try Research_pool.await worker with await_exn -> depart (); raise await_exn)
     else Research_pool.put_back worker);
    depart ();
    if job_running job then publish cancelled;
    raise exn in
  let install_locked owned () = job.worker <- owned in
  let commit worker =
    (* This stack exception frame precedes every allocation involving the
       worker, including its optional ownership handle. *)
    try
      before_start_commit ();
      if Atomic.get job.cancelled then raise Graded.Search_control.Cancelled;
      let owned = Some worker in
      let install = install_locked owned in
      Research_pool.give worker run;
      given := true;
      locked scheduler install;
      (* A session may have ended while the parent handed the work over and
         found no worker to await yet. Complete that cancellation here. *)
      if Atomic.get job.cancelled then Option.iter Research_pool.await (take_owned ());
      job
    with exn -> abort worker exn in
  commit (reserve ())

(* A finished job keeps the status it reached: a cancel that arrives after
   its result is not recorded. Holding [watch], under which the result is
   published, the test and the request are one step. *)
let cancel_job job = Mutex.protect job.watch (fun () -> if job_running job then Atomic.set job.cancelled true)
let job_cancelled job = Atomic.get job.cancelled

let set_job_progress job report =
  let value = Reporting report in
  let rec install () = match Atomic.get job.progress with
    | Closed -> ()
    | (Quiet | Reporting _) as previous ->
        if not (Atomic.compare_and_set job.progress previous value) then install () in
  install ()

(* How often a poll that waits for a job looks whether it has been
   cancelled; the job's end wakes it at once. *)
let await_interval = 0.05

let join_job job =
  let worker = locked job.scheduler (fun () ->
      if job_running job then None else (let worker = job.worker in job.worker <- None; worker)) in
  Option.iter Research_pool.await worker

(* Await each job's work, whatever another's raises, then raise the first
   exception a job's work ended with, or the first interrupt; the others
   are reported, since only one can propagate. *)
let join_all workers =
  let report exn =
    try Graded.Stderr_line.print ("graded_mcp: a background job ended with " ^ Printexc.to_string exn) with Sys_error _ -> () in
  let raised = List.fold_left (fun raised worker ->
      match Research_pool.await worker with
      | () -> raised
      | exception exn ->
          let backtrace = Printexc.get_raw_backtrace () in
          match raised with
          | None -> Some (exn, backtrace)
          | Some (first, _) when exn == Sys.Break && first != Sys.Break -> report first; Some (exn, backtrace)
          | Some _ -> report exn; raised) None workers in
  Option.iter (fun (exn, backtrace) -> Printexc.raise_with_backtrace exn backtrace) raised

(* A poll's wait computes nothing, so it is parked ({!Graded.Runtime_memory.parked}):
   agents polling their jobs must not keep a drained theory pool's
   compaction away from the checks those jobs wait for. *)
let await_job job ~seconds ~cancelled = Graded.Runtime_memory.parked @@ fun () ->
  let deadline = Deadline.after seconds in
  let waiting () = job_running job && not (Deadline.expired deadline) && not (cancelled ()) in
  let interval () = Float.max 0.001 (Float.min await_interval (Deadline.remaining deadline)) in
  match Unix.pipe ~cloexec:true () with
  | exception Unix.Unix_error _ ->
      (* Without descriptors to spare, the poll only looks. *)
      while waiting () do Unix.sleepf (interval ()) done
  | reader, writer ->
      let lend () = Mutex.protect job.watch (fun () -> job.watchers <- writer :: job.watchers) in
      let withdraw () = Mutex.protect job.watch (fun () ->
          job.watchers <- List.filter (fun watcher -> watcher <> writer) job.watchers) in
      Fun.protect ~finally:(fun () ->
          withdraw ();
          List.iter (fun descriptor -> try Unix.close descriptor with Unix.Unix_error _ -> ()) [reader; writer])
        (fun () ->
          Unix.set_nonblock writer;
          lend ();
          (* A descriptor that select cannot watch, as one numbered beyond
             FD_SETSIZE in a process holding many, leaves the rest of the
             wait only looking; the writer stays lent until it ends. *)
          let looking = ref false in
          (* A job that ended before the writer was lent is seen here. *)
          while waiting () do
            if !looking then Unix.sleepf (interval ()) else
            match Unix.select [reader] [] [] (interval ()) with
            | [], _, _ -> ()
            | _ -> ignore (Unix.read reader (Bytes.create 1) 0 1)
            | exception Unix.Unix_error (Unix.EINTR, _, _) -> ()
            | exception Unix.Unix_error _ -> looking := true
          done)

let stop_jobs jobs =
  List.iter cancel_job jobs;
  join_all (List.filter_map (fun job ->
      locked job.scheduler (fun () -> let worker = job.worker in job.worker <- None; worker)) jobs)

(* What a running job's operation is doing, as its polls report it, its
   times in seconds after the job's submission; read under the scheduler's
   lock, which guards the operation's admission. *)
let describe_activity job =
  let state, timing, operation = locked job.scheduler (fun () ->
    match Atomic.get job.activity with
    | Working timing -> State.Running, timing, None
    | Queued_operation {operation; queued_at} | Admitted_operation {operation; queued_at; _} as activity ->
        let admitted = operation_timing ~queued_at operation in
        let state = match activity, operation.admission with
          | Admitted_operation {attempt; _}, _ when Research_attempt.abandoned attempt.scope -> State.Abandoned
          | Admitted_operation {attempt; _}, _ when Atomic.get attempt.stop -> State.Stopping
          | (Queued_operation _ | Admitted_operation _ | Working _), Admitted _ -> State.Running
          | (Queued_operation _ | Admitted_operation _ | Working _), Awaiting_place -> State.Queued in
        state, admitted, Some operation) in
  (* What the operation waits for takes its account's lock, outside the
     scheduler's. *)
  match Option.map waits_now operation with
  | None | Some [] -> state, timing
  | Some waits -> state, timing @ ["waitingFor", J.Array (List.map (fun wait -> J.String wait) waits)]

let job_status handle job =
  let outcome = Atomic.get job.outcome in
  let status = status_name outcome in
  let terminal = match outcome with
    | Unfinished -> []
    | Completed result -> ["result", result]
    | Failed failure | Cancelled failure -> ["failure", failure] in
  let state, timing = match outcome with
    | Unfinished -> let state, timing = describe_activity job in State.name state, timing
    | Completed _ | Failed _ | Cancelled _ ->
        (* A finished job keeps its operation's times, but waits for nothing. *)
        status, List.remove_assoc "waitingFor" (snd (describe_activity job)) in
  (* The report is read outside every lock, as it takes the progress's own. *)
  let progress = match Atomic.get job.progress with
    | Reporting report -> report ()
    | Quiet | Closed -> J.Null in
  let progress = match[@warning "-4"] progress with
    | J.Null when state = State.name State.Queued -> J.Object ["activity", J.String "queued"; "for", J.String "an operation place"]
    | _ -> progress in
  J.Object (["job", J.String handle; "status", J.String status; "state", J.String state;
             "cancellationRequested", J.Bool (Atomic.get job.cancelled);
             "elapsedSeconds", J.integer (int_of_float (Option.value ~default:(Deadline.elapsed job.started) (Atomic.get job.ended)))]
            @ timing @ ["progress", progress] @ terminal)
