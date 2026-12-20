[@@@warning "+4"]

(** The handles of research objects; see the interface. *)
module Names = Map.Make (String)
module Numbers = Map.Make (Int)
module Owners = Map.Make (struct type t = int * int let compare = Stdlib.compare end)

type share = {key : int; bytes : int}

(* A source's key is even and a part's odd, so the two never collide. *)
let source snapshot = {key = 2 * Graded.Source.identity snapshot; bytes = Graded.Source.retained_bytes snapshot}
let parts = Atomic.make 0
let part ~bytes = {key = 2 * Atomic.fetch_and_add parts 1 + 1; bytes = max 0 bytes}

(* A handle's [client] is the tag of the call that created it, if any. *)
type 'value entry = { owner : int; client : string option; value : 'value option ref; size : int; shares : (int * int) list }

type 'value life = {active : bool ref; close_locked : unit -> 'value list}

type attempt_scope = {ids : string list; pending : bool ref; discard_locked : unit -> unit}

type 'value state = {
  shared : int Numbers.t;
  owned_shares : int Owners.t;
  bytes : int Numbers.t;
  total_bytes : int;
  objects : 'value entry Names.t;
  total_objects : int;
  counts : int Numbers.t;
  lives : 'value life Numbers.t;
  owner_objects : 'value entry Names.t Numbers.t;
  created : attempt_scope Numbers.t;
      (* IDs and preallocated cleanup scopes, without copied value graphs. *)
  serial : int;
}

type pending_session = {session_id : int; table : unit ref; mutable activated : bool}

type 'value t = {
  kind : 'value -> string;
  weight : 'value -> int;
  retains : 'value -> share list;
  kind_limit : string -> int option;
  before_add_commit : unit -> unit;
  before_end_commit : unit -> unit;
  before_discard_commit : unit -> unit;
  on_retire : 'value -> unit;
  recovery : string -> string;
  mutable dirty : bool;
  mutable state : 'value state;
  nonce : string;
  lock : Mutex.t;
  identity : unit ref;
  next_owner : int Atomic.t;
}

let limit = 2048
let byte_limit = 512 * 1024 * 1024
let owner_byte_limit = 128 * 1024 * 1024

let create ?(weight = fun _ -> 0) ?(retains = fun _ -> []) ?(kind_limit = fun _ -> None) ?(before_add_commit = fun () -> ()) ?(before_end_commit = fun () -> ()) ?(before_discard_commit = fun () -> ()) ?(on_retire = fun _ -> ())
    ?(recovery = fun _ -> "restore a checkpoint after reconnecting or a server restart") ~kind () =
  {kind; weight; retains; kind_limit; before_add_commit; before_end_commit; before_discard_commit; on_retire; recovery;
   dirty = false;
   state = {shared = Numbers.empty; owned_shares = Owners.empty; bytes = Numbers.empty; total_bytes = 0;
            objects = Names.empty; total_objects = 0; counts = Numbers.empty; lives = Numbers.empty; owner_objects = Numbers.empty; created = Numbers.empty; serial = 0};
   nonce = Printf.sprintf "%x-%x" (Unix.getpid ()) (Random.State.bits (Random.State.make_self_init ()));
   lock = Mutex.create (); identity = ref (); next_owner = Atomic.make 0}

let current_session = Domain.DLS.new_key (fun () -> None)
let current () = Domain.DLS.get current_session
let set_current session = Domain.DLS.set current_session session

let with_current owner action =
  let previous = current () in
  match (set_current owner; action ()) with
  | value -> set_current previous; value
  | exception error ->
      set_current previous;
      let backtrace = Printexc.get_raw_backtrace () in
      Printexc.raise_with_backtrace error backtrace
let session () = match current () with
  | Some session -> session
  | None -> invalid_arg "research handles belong to a connection's session"

let current_client_key = Domain.DLS.new_key (fun () -> None)
let current_client () = Domain.DLS.get current_client_key

let with_client client action =
  let previous = current_client () in
  match (Domain.DLS.set current_client_key client; action ()) with
  | value -> Domain.DLS.set current_client_key previous; value
  | exception error ->
      Domain.DLS.set current_client_key previous;
      let backtrace = Printexc.get_raw_backtrace () in
      Printexc.raise_with_backtrace error backtrace

(* Whether a call of [client] sees a handle created by a call of [created]:
   an untagged call sees every handle of its session, a tagged one only
   those its tag created. *)
let visible ~client created = match client with None -> true | Some _ -> created = client

let count key map = Option.value ~default:0 (Numbers.find_opt key map)
let owned_count key map = Option.value ~default:0 (Owners.find_opt key map)

(* Reserving an ID retains no live connection entry. Construction may fail
   afterwards without requiring an allocating session rollback. *)
let rec reserve_session table =
  let previous = Atomic.get table.next_owner in
  if previous = max_int then invalid_arg "research session IDs exhausted";
  let owner = previous + 1 in
  let pending = {session_id = owner; table = table.identity; activated = false} in
  if Atomic.compare_and_set table.next_owner previous owner then pending
  else reserve_session table

let pending_owner pending = pending.session_id

let held_state state owner = count owner state.counts
let active_state state owner = try !((Numbers.find owner state.lives).active) with Not_found -> false
let check_active state owner = if not (active_state state owner) then raise Graded.Search_control.Cancelled
let owner_objects state owner = try Numbers.find owner state.owner_objects with Not_found -> Names.empty
let forget_owner state owner =
  {state with counts = Numbers.remove owner state.counts; bytes = Numbers.remove owner state.bytes;
              lives = Numbers.remove owner state.lives; owner_objects = Numbers.remove owner state.owner_objects}


(* These operations build a replacement without changing any published map.
   Even failure allocating the last map or return value leaves the old table
   consistent; publication is one non-allocating pointer assignment. *)
let remove_state state id =
  match Names.find_opt id state.objects with
  | None -> state
  | Some {owner; size; shares; _} ->
      let shared, owned_shares, total, owned =
        List.fold_left (fun (shared, owned_shares, total, owned) (key, bytes) ->
            let remaining = Numbers.find key shared - 1 in
            let shared, total = if remaining = 0 then Numbers.remove key shared, total + bytes
              else Numbers.add key remaining shared, total in
            let remaining = Owners.find (owner, key) owned_shares - 1 in
            let owned_shares, owned = if remaining = 0 then Owners.remove (owner, key) owned_shares, owned + bytes
              else Owners.add (owner, key) remaining owned_shares, owned in
            shared, owned_shares, total, owned)
          (state.shared, state.owned_shares, size, size) shares in
      {state with shared; owned_shares;
                  objects = Names.remove id state.objects;
                  owner_objects = Numbers.add owner (Names.remove id (owner_objects state owner)) state.owner_objects;
                  total_objects = state.total_objects - 1;
                  total_bytes = state.total_bytes - total;
                  bytes = Numbers.add owner (count owner state.bytes - owned) state.bytes;
                  counts = Numbers.add owner (held_state state owner - 1) state.counts}

(* Dead entries retain only IDs, integer charges and empty cells. Reconcile
   those immutable indexes transactionally before admitting another mutation. *)
let compact_locked table =
  if table.dirty then (
    let original = table.state in
    let next = Names.fold (fun id entry state ->
        match !(entry.value) with None -> remove_state state id | Some _ -> state) original.objects original in
    let next = Numbers.fold (fun owner life state ->
        if !(life.active) then state else
          let state = Names.fold (fun id _ state -> remove_state state id) (owner_objects state owner) state in
          forget_owner state owner) original.lives next in
    let created = Numbers.filter (fun _ scope -> !(scope.pending)) next.created in
    let next = {next with created} in
    table.state <- next;
    table.dirty <- false)

let make_attempt_scope table key =
  let active = ref true and first_error = ref Exit and failed = ref false in
  let rec clear = function
    | [] -> ()
    | id :: rest ->
        (match Names.find id table.state.objects with
         | entry -> (match !(entry.value) with
           | None -> ()
           | Some value ->
               entry.value := None;
               (try table.on_retire value with error ->
                  if not !failed then (failed := true; first_error := error)))
         | exception Not_found -> ());
        clear rest in
  let discard_locked () =
    if !active then (
      active := false;
      table.dirty <- true;
      let scope = Numbers.find key table.state.created in
      clear scope.ids;
      if !failed then (
        let error = !first_error in
        first_error := Exit;
        failed := false;
        raise error);
      table.before_discard_commit ();
      compact_locked table) in
  {ids = []; pending = active; discard_locked}

let make_life table owner =
  let active = ref true in
  (* Every cleanup callback and mutable error slot exists before activation.
     Teardown never needs a list of the values it must detach. *)
  let first_error = ref Exit and failed = ref false in
  let clear _ (entry : 'value entry) = match !(entry.value) with
    | None -> ()
    | Some value ->
        entry.value := None;
        (try table.on_retire value with error ->
           if not !failed then (failed := true; first_error := error)) in
  let retire_locked () =
    active := false;
    table.dirty <- true;
    failed := false;
    first_error := Exit;
    Names.iter clear (owner_objects table.state owner);
    if !failed then (
      let error = !first_error in
      first_error := Exit;
      failed := false;
      raise error) in
  let prepare_locked () =
    compact_locked table;
    let state = table.state in
    let mine = owner_objects state owner in
    let values = Names.fold (fun _ entry values -> match !(entry.value) with
        | Some value -> value :: values | None -> values) mine [] in
    let next = Names.fold (fun id _ state -> remove_state state id) mine state |> fun state -> forget_owner state owner in
    table.before_end_commit ();
    next, values in
  let close_locked () =
    if not !active then [] else
      match prepare_locked () with
      | next, values ->
          (* Cancelling jobs is a preconfigured nonblocking atomic callback;
             no scheduler lock or join occurs under the handles lock. *)
          retire_locked ();
          table.state <- next;
          table.dirty <- false;
          values
      | exception error ->
          retire_locked ();
          let backtrace = Printexc.get_raw_backtrace () in
          Printexc.raise_with_backtrace error backtrace in
  {active; close_locked}

let activate_session table pending = Mutex.protect table.lock (fun () ->
    if pending.table != table.identity || pending.activated then
      invalid_arg "research pending session does not belong to this unopened connection";
    compact_locked table;
    let life = make_life table pending.session_id in
    let state = table.state in
    let next = {state with counts = Numbers.add pending.session_id 0 state.counts;
                           lives = Numbers.add pending.session_id life state.lives} in
    table.state <- next;
    pending.activated <- true)

let open_session table =
  let pending = reserve_session table in
  activate_session table pending;
  pending.session_id

let remove table id = Mutex.protect table.lock (fun () -> compact_locked table; table.state <- remove_state table.state id)

let add table value =
  let owner = session () in
  let kind = table.kind value and size = max 0 (table.weight value) in
  let shares = List.map (fun share -> share.key, share.bytes) (table.retains value)
               |> List.sort_uniq (fun (left, _) (right, _) -> Int.compare left right) in
  let kind_limit = table.kind_limit kind in
  Mutex.protect table.lock (fun () ->
    compact_locked table;
    let state = table.state in
    check_active state owner;
    let own_bytes = count owner state.bytes in
    let total = size + List.fold_left (fun bytes (key, size) -> if Numbers.mem key state.shared then bytes else bytes + size) 0 shares in
    let owned = size + List.fold_left (fun bytes (key, size) -> if Owners.mem (owner, key) state.owned_shares then bytes else bytes + size) 0 shares in
    if total > byte_limit - state.total_bytes || owned > owner_byte_limit - own_bytes then
      Tool_failure.fail "handle.memory_limit" "retained research source payloads reached their memory allowance; release unused handles";
    Option.iter (fun most ->
        let held = Names.fold (fun _ entry held -> match !(entry.value) with
            | Some value when table.kind value = kind -> held + 1
            | Some _ | None -> held) (owner_objects state owner) 0 in
        if held >= most then
          Tool_failure.fail "handle.limit" (Printf.sprintf
            "this connection holds %d %s handles, the most it may; release unused ones, or reuse or extend one already open" held kind))
      kind_limit;
    let attempt = Research_scheduler.current () in
    if Option.fold ~none:false ~some:Research_scheduler.abandoned attempt then raise Graded.Search_control.Cancelled;
    if held_state state owner >= limit then
      Tool_failure.fail "handle.limit" "research object limit reached; release unused handles";
    let serial = state.serial + 1 in
    let id = Printf.sprintf "%s:%s:%d" kind table.nonce serial in
    let shared, owned_shares = List.fold_left (fun (shared, owned_shares) (key, _) ->
        Numbers.add key (1 + count key shared) shared,
        Owners.add (owner, key) (1 + owned_count (owner, key) owned_shares) owned_shares)
        (state.shared, state.owned_shares) shares in
    let created = match attempt with
      | None -> state.created
      | Some attempt -> let key = Research_scheduler.identity attempt in
          let scope = match Numbers.find_opt key state.created with
            | Some scope -> scope | None -> make_attempt_scope table key in
          Numbers.add key {scope with ids = id :: scope.ids} state.created in
    let entry = {owner; client = current_client (); value = ref (Some value); size; shares} in
    let next = {state with serial; shared; owned_shares; created;
                           objects = Names.add id entry state.objects;
                           owner_objects = Numbers.add owner (Names.add id entry (owner_objects state owner)) state.owner_objects;
                           total_objects = state.total_objects + 1;
                           total_bytes = state.total_bytes + total;
                           bytes = Numbers.add owner (own_bytes + owned) state.bytes;
                           counts = Numbers.add owner (held_state state owner + 1) state.counts} in
    table.before_add_commit ();
    table.state <- next;
    id)

(* A handle is [kind:nonce:serial], and its table's nonce is unique to it. *)
let marker table = ":" ^ table.nonce ^ ":"

let issued table id =
  match String.split_on_char ':' id with
  | [kind; nonce; serial] ->
      kind <> "" && nonce = table.nonce && serial <> ""
      && String.for_all (function '0' .. '9' -> true | _ -> false) serial
  | _ -> false

(* The advice for a handle not held follows the kind its text names. *)
let unknown table id =
  let advice = match String.split_on_char ':' id with
    | [kind; _; _] -> table.recovery kind
    | _ -> table.recovery "" in
  Tool_failure.fail "handle.unknown"
    ("unknown or released research handle; handles belong to the connection that created them, so " ^ advice)

let resize table id ~weight =
  if weight < 0 then invalid_arg "handle weight must be nonnegative";
  let owner = session () in
  Mutex.protect table.lock (fun () ->
      compact_locked table;
      let state = table.state in
      check_active state owner;
      let entry = match Names.find_opt id state.objects with
        | Some entry when entry.owner = owner -> entry
        | _ -> unknown table id in
      let delta = weight - entry.size in
      let own_bytes = count owner state.bytes in
      if delta > byte_limit - state.total_bytes || delta > owner_byte_limit - own_bytes then
        Tool_failure.fail "handle.memory_limit" "retained research payloads reached their memory allowance; release unused handles";
      let next = {state with objects = Names.add id {entry with size = weight} state.objects;
                             total_bytes = state.total_bytes + delta;
                             bytes = Numbers.add owner (own_bytes + delta) state.bytes} in
      table.state <- next)

let get table id =
  let owner = session () and client = current_client () in
  Mutex.protect table.lock (fun () ->
    check_active table.state owner;
    match Names.find_opt id table.state.objects with
    | Some {owner = holder; client = created; value; _} when holder = owner && visible ~client created ->
        (match !value with Some value -> value | None -> unknown table id)
    | Some {owner = holder; client = created; _} when holder = owner ->
        Tool_failure.fail "handle.unknown"
          (Printf.sprintf "research handle %s was created by %s of this connection, not by client %s; \
                           call as that client, or without a client"
             id (Option.fold ~none:"an untagged call" ~some:(Printf.sprintf "client %s") created)
             (Option.value ~default:"" client))
    | _ -> unknown table id)

let owned_state ~client state owner =
  Names.fold (fun id entry owned -> match !(entry.value) with
      | Some value when visible ~client entry.client -> (id, entry.client, value) :: owned
      | Some _ | None -> owned) (owner_objects state owner) []
  |> List.rev

let owned table =
  let owner = session () and client = current_client () in
  Mutex.protect table.lock (fun () ->
      check_active table.state owner;
      List.map (fun (id, _, value) -> id, value) (owned_state ~client table.state owner))

let release table plan =
  let owner = session () and client = current_client () in
  Mutex.protect table.lock (fun () ->
    compact_locked table;
    let state = table.state in
    check_active state owner;
    let owned = owned_state ~client state owner in
    let selected = List.sort_uniq String.compare (plan owned) in
    let owned = List.map (fun (id, _, value) -> id, value) owned in
    (* Resolve every value before removing anything: validation and ownership
       remain atomic, while disposal of the returned values needs no lock. *)
    let released = List.map (fun id -> match List.assoc_opt id owned with
        | Some value -> id, value
        | None -> unknown table id) selected in
    let next = List.fold_left (fun state (id, _) -> remove_state state id) state released in
    table.state <- next;
    released)

let end_session table owner =
  (* The cleanup callbacks were prepared at activation. Unlike a fresh
     [Mutex.protect ... (fun () -> ...)], this entry point allocates no guard
     closure before it can dispatch to the owner's retirement scope. *)
  Mutex.lock table.lock;
  match Numbers.find owner table.state.lives with
  | life ->
      (match life.close_locked () with
       | values -> Mutex.unlock table.lock; values
       | exception error ->
           Mutex.unlock table.lock;
           let backtrace = Printexc.get_raw_backtrace () in
           Printexc.raise_with_backtrace error backtrace)
  | exception Not_found -> Mutex.unlock table.lock; []
  | exception error ->
      Mutex.unlock table.lock;
      let backtrace = Printexc.get_raw_backtrace () in
      Printexc.raise_with_backtrace error backtrace

let discard table attempt =
  (* The cleanup scope is allocated before its first handle is published.
     Clear value graphs before allocating replacement accounting maps. *)
  Mutex.lock table.lock;
  match Numbers.find (Research_scheduler.identity attempt) table.state.created with
  | scope ->
      (match scope.discard_locked () with
       | () -> Mutex.unlock table.lock
       | exception error ->
           Mutex.unlock table.lock;
           let backtrace = Printexc.get_raw_backtrace () in
           Printexc.raise_with_backtrace error backtrace)
  | exception Not_found -> Mutex.unlock table.lock
  | exception error ->
      Mutex.unlock table.lock;
      let backtrace = Printexc.get_raw_backtrace () in
      Printexc.raise_with_backtrace error backtrace

let complete table attempt = Mutex.protect table.lock (fun () ->
    compact_locked table;
    let state = table.state in
    let next = {state with created = Numbers.remove (Research_scheduler.identity attempt) state.created} in
    table.state <- next)

let held_live state owner =
  if not (active_state state owner) then 0 else
    Names.fold (fun _ entry count -> match !(entry.value) with None -> count | Some _ -> count + 1)
      (owner_objects state owner) 0
let held table owner = Mutex.protect table.lock (fun () ->
    if table.dirty then held_live table.state owner
    else if active_state table.state owner then held_state table.state owner else 0)
let total table = Mutex.protect table.lock (fun () ->
    Numbers.fold (fun owner count total ->
        if table.dirty then total + held_live table.state owner
        else if active_state table.state owner then total + count else total) table.state.counts 0)
let sessions table = Mutex.protect table.lock (fun () -> Numbers.fold (fun _ life total -> if !(life.active) then total + 1 else total) table.state.lives 0)
let pending_attempts table = Mutex.protect table.lock (fun () ->
    Numbers.fold (fun _ scope count -> if !(scope.pending) then count + 1 else count) table.state.created 0)
let values table = Mutex.protect table.lock (fun () -> Names.fold (fun _ entry values -> match !(entry.value) with Some value -> value :: values | None -> values) table.state.objects [])

let retained_bytes table = Mutex.protect table.lock (fun () -> table.state.total_bytes)
