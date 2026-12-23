[@@@warning "+4"]

(** Composing proposed source files and writing them into the workspace
    durably and atomically; see the interface. *)
open Graded
module J = Graded_wire.Json

let apply_replacements text replacements =
  List.fold_left (fun (index, text) (old, next) ->
      if old = "" then Tool_failure.invalid_argument (Printf.sprintf "replacements[%d]: old text is empty" index);
      match Text.occurrences text old with
      | [position] ->
          if String.length next > Document_engine.default_limits.max_document_bytes
                                  - (String.length text - String.length old) then
            Tool_failure.fail Commit_source_limit "a replacement exceeds the 8 MiB source limit";
          index + 1, String.sub text 0 position ^ next
                     ^ String.sub text (position + String.length old) (String.length text - position - String.length old)
      | [] -> Tool_failure.fail Commit_replacement
                (Printf.sprintf "replacements[%d]: old text is missing from the current file" index)
      | found -> Tool_failure.fail Commit_replacement
                   (Printf.sprintf "replacements[%d]: old text is ambiguous (%d occurrences)" index (List.length found)))
    (0, text) replacements |> snd

(* The changed runs of lines between two line arrays, as
   [(first, last, replacement)]: the lines of [before] from [first] up to
   [last] are replaced by [replacement], in order of [first]. A shortest edit
   script (Myers): the furthest point reached on each diagonal is kept for
   each number of differences, and the path is read back from the end. *)
let changed_runs before after =
  let n = Array.length before and m = Array.length after in
  let offset = n + m + 1 in
  let furthest = Array.make (2 * offset + 1) 0 in
  let down k differences reached =
    k = - differences || (k <> differences && reached.(offset + k - 1) < reached.(offset + k + 1)) in
  let rec search differences snapshots =
    let snapshots = Array.copy furthest :: snapshots in
    let rec diagonal k =
      if k > differences then false
      else
        let x = if down k differences furthest then furthest.(offset + k + 1) else furthest.(offset + k - 1) + 1 in
        let rec slide x = if x < n && x - k < m && before.(x) = after.(x - k) then slide (x + 1) else x in
        let x = slide x in
        furthest.(offset + k) <- x;
        (x >= n && x - k >= m) || diagonal (k + 2) in
    if diagonal (- differences) then differences, Array.of_list (List.rev snapshots)
    else search (differences + 1) snapshots in
  let differences, snapshots = search 0 [] in
  (* Each difference is a line of [before] deleted, or a line of [after]
     inserted before the line of [before] the path has reached. *)
  let rec back differences x y steps =
    if differences = 0 then steps
    else
      let reached = snapshots.(differences) in
      let k = x - y in
      let inserted = down k differences reached in
      let k' = if inserted then k + 1 else k - 1 in
      let x' = reached.(offset + k') in
      let y' = x' - k' in
      back (differences - 1) x' y' ((if inserted then (x', x', [after.(y')]) else (x', x' + 1, [])) :: steps) in
  List.fold_left (fun runs (first, last, lines) -> match runs with
      | (first', last', lines') :: rest when last' = first -> (first', last, lines' @ lines) :: rest
      | _ -> (first, last, lines) :: runs) [] (back differences n m [])
  |> List.rev

let replacements before after =
  (* Each line keeps its line break, so that a run of lines replaced by
     nothing takes its breaks with it. *)
  let lines text =
    let parts = String.split_on_char '\n' text in
    let count = List.length parts in
    Array.of_list (List.mapi (fun index line -> if index < count - 1 then line ^ "\n" else line) parts) in
  let joined lines = String.concat "" lines in
  (* The text as the replacements so far leave it, and how far its lines
     have moved from those of [before]. *)
  let current = ref (lines before) and shift = ref 0 in
  List.map (fun (first, last, inserted) ->
      let text = !current in
      let first = first + !shift and last = last + !shift in
      let sub from until = Array.to_list (Array.sub text from (until - from)) in
      let whole = joined (Array.to_list text) in
      (* Widen the context a line either way until [old] occurs once. *)
      let rec widen above below =
        let old = joined (sub (first - above) (last + below)) in
        if (old <> "" && List.length (Text.occurrences whole old) = 1)
           || (first - above = 0 && last + below = Array.length text) then old, above, below
        else widen (if first - above > 0 then above + 1 else above) (if last + below < Array.length text then below + 1 else below) in
      let old, above, below = widen 0 0 in
      let next = joined (sub (first - above) first @ inserted @ sub last (last + below)) in
      current := Array.concat [Array.sub text 0 first; Array.of_list inserted; Array.sub text last (Array.length text - last)];
      shift := !shift + List.length inserted - (last - first);
      old, next) (changed_runs (lines before) (lines after))

type embedded = Verified | Unverified

let no_new_ml before after =
  let scan source =
    let recovered = ref None in
    let document, incomplete = match Theory_syntax.parse ~on_failure:(fun document -> recovered := Some document) source with
      | Ok document -> Some document, false | Error _ -> !recovered, true in
    let commands = Option.fold ~none:[] ~some:(fun document -> document.Theory_syntax.commands) document in
    let scopes = ref [] in
    let ml = List.filter_map (fun (command : Theory_syntax.command) ->
        (* Only ML and method blocks are kept. *)
        match[@warning "-4"] command.node with
        | ML _ | Method _ -> Some (!scopes, Source.slice command.range)
        | Scope (Command.Namespace _ | Command.Include_scope _) | Context _ | Locale {opening = true; _} ->
            scopes := Source.slice command.range :: !scopes; None
        | Scope Command.End -> scopes := (match !scopes with _ :: rest -> rest | [] -> []); None
        | _ -> None) commands in
    let tail = if not incomplete then None else
        let start = List.fold_left (fun stop (command : Theory_syntax.command) -> max stop command.range.stop) 0 commands in
        let text = Source.text source in Some (String.sub text start (String.length text - start)) in
    ml, tail in
  let old, old_tail = scan before and next, next_tail = scan after in
  (* A recovered parse says nothing about its remaining source. Only an
     unchanged, previously unparsed tail can be carried across safely. *)
  let unverified = Option.is_some next_tail && next_tail <> old_tail in
  let rec preserved available = function
    | [] -> true
    | text :: rest ->
        let rec take earlier = function
          | [] -> None
          | item :: remaining when item = text -> Some (List.rev_append earlier remaining)
          | item :: remaining -> take (item :: earlier) remaining in
        (match take [] available with Some remaining -> preserved remaining rest | None -> false) in
  if not (preserved old next) then
    Tool_failure.fail Commit_embedded_ml "new or modified embedded OCaml is disabled for research source proposals";
  if unverified then Unverified else Verified

let unverified_failure () =
  Tool_failure.fail Commit_embedded_ml "cannot verify embedded OCaml in changed, unparsed source"

let changed_end before after =
  let a = String.length before and b = String.length after in
  let suffix = ref 0 in
  while !suffix < a && !suffix < b && before.[a - !suffix - 1] = after.[b - !suffix - 1] do incr suffix done;
  b - !suffix

type staged = { uri : string; destination : string; temporary : string; directories : string list }

let discard staged =
  (try if staged.temporary <> "" then Sys.remove staged.temporary with Sys_error _ -> ());
  List.iter (fun directory -> try Unix.rmdir directory with Unix.Unix_error _ -> ()) (List.rev staged.directories)

let stage workspace ~uri ~existed text =
  (* A symbolic link to a theory file is replaced through, so that its
     target takes the text and the link remains; renaming onto the link
     itself would silently replace it with a regular file. The workspace has
     already resolved the same link to find the theory's name, so the target
     lies beneath the root. *)
  let path = let path = Workspace.path_of_uri uri in
    if existed then (try Unix.realpath path with Unix.Unix_error _ -> path) else path in
  let directories = Workspace.create_parents workspace path in
  let temporary, channel =
    try Filename.open_temp_file ~perms:0o644 ~temp_dir:(Filename.dirname path) ".graded-" ".tmp"
    with exn -> discard {uri; destination = path; temporary = ""; directories}; raise exn in
  let staged = {uri; destination = path; temporary; directories} in
  try
    Fun.protect ~finally:(fun () -> close_out_noerr channel) (fun () ->
        output_string channel text; flush channel;
        if existed then Unix.fchmod (Unix.descr_of_out_channel channel) (Unix.stat path).st_perm;
        Unix.fsync (Unix.descr_of_out_channel channel));
    staged
  with exn -> discard staged; raise exn

(* A rename, and each directory created for it, is durable once the directory
   holding it is synchronised. A failure is reported even though the rename
   has already happened, so the caller can retry the pending synchronisation. *)
let sync_directory directory =
  let descriptor = Unix.openfile directory [Unix.O_RDONLY; Unix.O_CLOEXEC] 0 in
  Fun.protect ~finally:(fun () -> Unix.close descriptor) (fun () -> Unix.fsync descriptor)

let sync_install staged =
  List.iter sync_directory (Filename.dirname staged.destination
                            :: List.map Filename.dirname staged.directories |> List.sort_uniq String.compare)

let install workspace staged ~before ~after_install =
  (* Anything but the recorded text means the destination moved. *)
  (match[@warning "-4"] Workspace.read workspace (Workspace.name_of_uri workspace staged.uri), before with
   | Ok actual, Some before when Source.text actual = before -> ()
   | Error _, None when not (Sys.file_exists staged.destination) -> ()
   | _ -> Tool_failure.fail Commit_destination_changed "destination changed while writing the prepared edit");
  Unix.rename staged.temporary staged.destination;
  after_install ();
  sync_install staged

let sync_removal ~uri =
  let path = Workspace.path_of_uri uri in
  let descriptor = Unix.openfile (Filename.dirname path) [Unix.O_RDONLY; Unix.O_CLOEXEC] 0 in
  Fun.protect ~finally:(fun () -> Unix.close descriptor) (fun () -> Unix.fsync descriptor)

let remove workspace ~uri ~before ~after_remove =
  let path = Workspace.path_of_uri uri in
  (* Anything but the recorded text means the source moved. *)
  (match[@warning "-4"] Workspace.read workspace (Workspace.name_of_uri workspace uri) with
   | Ok actual when Source.text actual = before -> ()
   | _ -> Tool_failure.fail Commit_source_changed "a file the prepared edit removes changed while it was applied");
  Sys.remove path;
  after_remove ();
  sync_removal ~uri

(* Applications are recorded under the root, so that a retry whose token its
   server no longer knows, as after a dropped connection or a restart, still
   learns the earlier outcome. The directories are private to the user. *)
let record_path workspace key =
  Filename.concat (Workspace.state_directory workspace "commits") (Digest.to_hex (Digest.string key) ^ ".json")

(* Every application to a workspace holds its commit lock, a lock file under
   .graded/locks that each authority for the physical workspace takes, in
   this process or another, while it checks, stages, installs and records.
   POSIX record locks belong to processes, not domains, and closing any
   descriptor of the file releases the process's lock; so a mutex for the
   lock file orders this process's domains, and only its holder opens the
   file. The process's turn is given in arrival order: each application
   queues a ticket, and only the oldest ticket may take the turn once it is
   free, so an application rechecking a stale token under the lock delays
   the later ones without letting them overtake one another. The registry
   of these turns retains none once unused. *)
module Tickets = Set.Make (Int)

type turn = {
  mutable held : bool;
  mutable queue : Tickets.t;  (** Waiting tickets, the oldest the least. *)
  mutable users : int;
}

let locks_guard = Mutex.create ()
let locks : (string, turn) Hashtbl.t = Hashtbl.create 8
let tickets = ref 0

(* A waiting application polls, so that its call's cancellation and time
   limit stop it while another holds the lock; one stopped gives up its
   ticket. It looks again after a pause that doubles from a millisecond to
   [longest_pause], so that a short wait ends promptly and a long one costs
   little. *)
let longest_pause = 0.05

let rec pausing ~poll ~pause attempt =
  poll ();
  if not (attempt ()) then (Unix.sleepf pause; pausing ~poll ~pause:(Float.min longest_pause (2. *. pause)) attempt)

let with_file_lock ~poll path action =
  let turn, ticket = Mutex.protect locks_guard (fun () ->
      let turn = match Hashtbl.find_opt locks path with
        | Some turn -> turn
        | None -> let turn = {held = false; queue = Tickets.empty; users = 0} in Hashtbl.add locks path turn; turn in
      incr tickets;
      turn.users <- turn.users + 1;
      turn.queue <- Tickets.add !tickets turn.queue;
      turn, !tickets) in
  let leave () = Mutex.protect locks_guard (fun () ->
      turn.queue <- Tickets.remove ticket turn.queue;
      turn.users <- turn.users - 1;
      if turn.users = 0 then Hashtbl.remove locks path) in
  Fun.protect ~finally:leave (fun () ->
    let take () = Mutex.protect locks_guard (fun () ->
        match Tickets.min_elt_opt turn.queue with
        | Some oldest when oldest = ticket && not turn.held ->
            turn.held <- true; turn.queue <- Tickets.remove ticket turn.queue; true
        | Some _ | None -> false) in
    pausing ~poll ~pause:0.001 take;
    Fun.protect ~finally:(fun () -> Mutex.protect locks_guard (fun () -> turn.held <- false)) (fun () ->
      let fd = Unix.openfile path [Unix.O_CREAT; Unix.O_RDWR; Unix.O_CLOEXEC] 0o600 in
      Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
        let lock () = match Unix.lockf fd Unix.F_TLOCK 0 with
          | () -> true
          | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EACCES | Unix.EINTR), _, _) -> false in
        if not (lock ()) then pausing ~poll ~pause:0.001 lock;
        action ())))

let commit_lock workspace = Filename.concat (Workspace.state_directory workspace "locks") "commit.lock"

let collections_lock = Mutex.create ()

(* Whether housekeeping recorded in [table] is due for the workspace's root,
   at most once per five minutes; if so, it is recorded as done now. *)
let due table workspace ~now =
  let root = Workspace.root workspace in
  Mutex.protect collections_lock (fun () ->
      match Hashtbl.find_opt table root with
      | Some previous when now -. previous < 300. -> false
      | _ ->
          if Hashtbl.length table >= 64 then Hashtbl.reset table;
          Hashtbl.replace table root now; true)

let collections : (string, float) Hashtbl.t = Hashtbl.create 4
let sweeps : (string, float) Hashtbl.t = Hashtbl.create 4

(* What an application that stopped between staging and installing a file,
   as in a crash, leaves beside its destination: [stage]'s temporary copy. *)
let staging_leftover name = String.starts_with ~prefix:".graded-" name && Filename.check_suffix name ".tmp"

let sweep workspace =
  let rec walk directory removed =
    match Sys.readdir directory with
    | exception Sys_error _ -> removed
    | names ->
        Array.fold_left (fun removed name ->
            let path = Filename.concat directory name in
            (* A theory is no directory and no leftover, so it is not examined. *)
            if Filename.check_suffix name ".grd" then removed
            else match[@warning "-4"] Unix.lstat path with
              | {st_kind = Unix.S_DIR; _} -> walk path removed
              | {st_kind = Unix.S_REG; _} when staging_leftover name ->
                  (try Sys.remove path; removed + 1 with Sys_error _ -> removed)
              | _ -> removed
              | exception Unix.Unix_error _ -> removed) removed names in
  walk (Workspace.root workspace) 0

(* A durable intent binds a key before the first source change. An attempt
   that changes no file removes its intent on an ordinary return or failure.
   Holding the lock, under which every file is staged, it first sweeps the
   staged copies earlier applications left, at most once per five minutes
   for a root: housekeeping, whose failure does not stop the application. *)
let with_application ?(poll = fun () -> ()) workspace ~key ~token action =
  with_file_lock ~poll (commit_lock workspace) (fun () ->
      (if due sweeps workspace ~now:(Unix.gettimeofday ()) then
         try ignore (sweep workspace) with Sys_error _ | Unix.Unix_error _ -> ());
      let path = record_path workspace key in
      if Sys.file_exists path then (
        let binding = J.parse ~max_bytes:(1024 * 1024) (In_channel.with_open_bin path In_channel.input_all) in
        if J.field "key" J.as_string binding <> key || J.field "token" J.as_string binding <> token then
          Tool_failure.fail Commit_key_conflict "this idempotency key was already used to apply another edit");
      action ())

let retention = 30. *. 24. *. 60. *. 60.

let collect ?(now = Unix.gettimeofday ()) workspace =
  let directory = Workspace.state_directory workspace "commits" in
  Array.fold_left (fun removed name ->
      let path = Filename.concat directory name in
      (* Only an old regular file is removed. *)
      match[@warning "-4"] Unix.lstat path with
      | {st_kind = Unix.S_REG; st_mtime; _} when now -. st_mtime > retention ->
          (try Sys.remove path; removed + 1 with Sys_error _ -> removed)
      | _ -> removed
      | exception Unix.Unix_error _ -> removed) 0 (Sys.readdir directory)

let record_text ~key ~token ~status files =
  J.encode ~max_bytes:(1024 * 1024) (J.Object [
      "format", J.String "graded-commit-2"; "key", J.String key; "token", J.String token; "status", J.String status;
      "files", J.Array (List.map (fun (uri, text) -> J.Object
          ["uri", J.String uri;
           "digest", Option.fold ~none:J.Null ~some:(fun text -> J.String (Workspace.digest text)) text]) files)])

(* Check the largest possible receipt before installing anything, including
   a source removal for every move. Partial receipts contain a subset. *)
let validate_record ~key ~token files =
  try ignore (record_text ~key ~token ~status:"partial_or_refused" files) with
  | J.Unencodable _ -> Tool_failure.fail Commit_record_too_large "the application receipt exceeds the record size limit"

let collect_periodically workspace =
  let now = Unix.gettimeofday () in
  if due collections workspace ~now then ignore (collect ~now workspace)

let record workspace ~key ~token ~status files =
  let path = record_path workspace key in
  let text = record_text ~key ~token ~status files in
  let temporary, channel = Filename.open_temp_file ~temp_dir:(Filename.dirname path) ".graded-" ".tmp" in
  Fun.protect ~finally:(fun () -> close_out_noerr channel; if Sys.file_exists temporary then Sys.remove temporary) (fun () ->
      output_string channel text; flush channel; Unix.fsync (Unix.descr_of_out_channel channel);
      close_out channel; Unix.rename temporary path);
  sync_directory (Filename.dirname path);
  (* Collecting old records is housekeeping: the application is recorded. *)
  try collect_periodically workspace with Refusal.Refused _ | Sys_error _ | Unix.Unix_error _ -> ()

let clear_record workspace ~key =
  let path = record_path workspace key in
  if Sys.file_exists path then (Sys.remove path; sync_directory (Filename.dirname path))

let recorded workspace ~key =
  let path = record_path workspace key in
  if not (Sys.file_exists path) then None
  else
    (* A preceding record attempt may have renamed the synced file but
       failed to sync its directory. Do not replay success until that sync
       succeeds, including when the original token is no longer live. *)
    let () = sync_directory (Filename.dirname path) in
    let json = J.parse ~max_bytes:(1024 * 1024) (In_channel.with_open_bin path In_channel.input_all) in
    if J.field "key" J.as_string json <> key then None
    else
      let status = J.field "status" J.as_string json in
      let files = J.field "files" (J.elements (fun file ->
          let uri = J.field "uri" J.as_string file in
          (* Only JSON null is absent. *)
          let digest = J.field "digest" (function[@warning "-4"] J.Null -> None | value -> Some (J.as_string value)) file in
          let unchanged () = match Workspace.read workspace (Workspace.name_of_uri workspace uri), digest with
            | Ok source, Some digest -> Workspace.digest (Source.text source) = digest
            | Error _, None -> not (Sys.file_exists (Workspace.path_of_uri uri))
            | Ok _, None | Error _, Some _ -> false
            | exception Invalid_argument _ -> false in
          J.Object (["uri", J.String uri; "status", J.String (if status = "in_progress" then "in_progress" else "applied")] @
                    (if status = "in_progress" then [] else ["unchanged", J.Bool (unchanged ())]) @
                    if status <> "in_progress" && Option.is_none digest then ["removed", J.Bool true] else []))) json in
      Some (J.field "token" J.as_string json, status, files)
