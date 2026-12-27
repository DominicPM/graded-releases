[@@@warning "+4"]

(** Composing proposed source files and writing them into the workspace
    durably and atomically; see the interface. *)
open Graded
module J = Graded_wire.Json

type refusal =
  | Empty_old of int
  | Missing_old of int
  | Ambiguous_old of {index : int; occurrences : int}
  | Replacement_too_large
  | New_embedded_ml
  | Unverified_embedded_ml
  | Destination_changed
  | Source_changed
  | Key_conflict
  | Record_too_large

exception Refused of refusal

let refuse refusal = raise (Refused refusal)

let describe = function
  | Empty_old index -> Printf.sprintf "replacements[%d]: old text is empty" index
  | Missing_old index -> Printf.sprintf "replacements[%d]: old text is missing from the current file" index
  | Ambiguous_old {index; occurrences} ->
      Printf.sprintf "replacements[%d]: old text is ambiguous (%d occurrences)" index occurrences
  | Replacement_too_large -> "a replacement exceeds the 8 MiB source limit"
  | New_embedded_ml -> "new or modified embedded OCaml is disabled for research source proposals"
  | Unverified_embedded_ml -> "cannot verify embedded OCaml in changed, unparsed source"
  | Destination_changed -> "destination changed while writing the prepared edit"
  | Source_changed -> "a file the prepared edit removes changed while it was applied"
  | Key_conflict -> "this idempotency key was already used to apply another edit"
  | Record_too_large -> "the application receipt exceeds the record size limit"

let apply_replacements text replacements =
  List.fold_left (fun (index, text) (old, next) ->
      if old = "" then refuse (Empty_old index);
      match Text.occurrences text old with
      | [position] ->
          if String.length next > Document_engine.default_limits.max_document_bytes
                                  - (String.length text - String.length old) then
            refuse Replacement_too_large;
          index + 1, String.sub text 0 position ^ next
                     ^ String.sub text (position + String.length old) (String.length text - position - String.length old)
      | [] -> refuse (Missing_old index)
      | found -> refuse (Ambiguous_old {index; occurrences = List.length found}))
    (0, text) replacements |> snd

(* The most differences a line comparison looks for before it takes every
   line between the common prefix and suffix as changed, so that its time
   and memory, which grow with the square of the differences, stay small. *)
let compared_differences = 1000

(* The changed runs of lines between two line arrays, as
   [(first, last, replacement)]: the lines of [before] from [first] up to
   [last] are replaced by [replacement], in order of [first]. A shortest edit
   script (Myers) of the lines between the arrays' common prefix and suffix:
   the furthest point reached on each diagonal is kept for each number of
   differences, and the path is read back from the end. Past
   [compared_differences], those lines are one run. *)
let changed_runs before after =
  let prefix = ref 0 in
  while !prefix < Array.length before && !prefix < Array.length after && before.(!prefix) = after.(!prefix) do
    incr prefix done;
  let prefix = !prefix in
  let suffix = ref 0 in
  while !suffix < Array.length before - prefix && !suffix < Array.length after - prefix
        && before.(Array.length before - !suffix - 1) = after.(Array.length after - !suffix - 1) do incr suffix done;
  let n = Array.length before - prefix - !suffix and m = Array.length after - prefix - !suffix in
  let limit = min (n + m) compared_differences in
  let offset = limit + 1 in
  let furthest = Array.make (2 * offset + 1) 0 in
  (* [reached k] is the furthest point on diagonal [k]. *)
  let down k differences reached =
    k = - differences || (k <> differences && reached (k - 1) < reached (k + 1)) in
  (* Each snapshot keeps the diagonals the path can have come from. *)
  let rec search differences snapshots =
    if differences > limit then None
    else
      let snapshots = Array.sub furthest (offset - differences) (2 * differences + 1) :: snapshots in
      let rec diagonal k =
        if k > differences then false
        else
          let x = if down k differences (fun k -> furthest.(offset + k)) then furthest.(offset + k + 1)
            else furthest.(offset + k - 1) + 1 in
          let rec slide x = if x < n && x - k < m && before.(prefix + x) = after.(prefix + x - k) then slide (x + 1) else x in
          let x = slide x in
          furthest.(offset + k) <- x;
          (x >= n && x - k >= m) || diagonal (k + 2) in
      if diagonal (- differences) then Some (differences, Array.of_list (List.rev snapshots))
      else search (differences + 1) snapshots in
  (* Each difference is a line of [before] deleted, or a line of [after]
     inserted before the line of [before] the path has reached. *)
  let rec back snapshots differences x y steps =
    if differences = 0 then steps
    else
      let reached k = snapshots.(differences).(k + differences) in
      let k = x - y in
      let inserted = down k differences reached in
      let k' = if inserted then k + 1 else k - 1 in
      let x' = reached k' in
      let y' = x' - k' in
      back snapshots (differences - 1) x' y'
        ((if inserted then (prefix + x', prefix + x', [after.(prefix + y')]) else (prefix + x', prefix + x' + 1, [])) :: steps) in
  match search 0 [] with
  | None -> [prefix, prefix + n, Array.to_list (Array.sub after prefix m)]
  | Some (differences, snapshots) ->
      List.fold_left (fun runs (first, last, lines) -> match runs with
          | (first', last', lines') :: rest when last' = first -> (first', last, lines' @ lines) :: rest
          | _ -> (first, last, lines) :: runs) [] (back snapshots differences n m [])
      |> List.rev

let changed_lines before after =
  let lines text = Array.of_list (String.split_on_char '\n' text) in
  let after = lines after in
  let changed = Array.make (Array.length after) false in
  ignore (List.fold_left (fun shift (first, last, inserted) ->
      List.iteri (fun index _ -> changed.(first + shift + index) <- true) inserted;
      shift + List.length inserted - (last - first)) 0 (changed_runs (lines before) after));
  changed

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
    refuse New_embedded_ml;
  if unverified then Unverified else Verified

let changed_end before after =
  let a = String.length before and b = String.length after in
  let suffix = ref 0 in
  while !suffix < a && !suffix < b && before.[a - !suffix - 1] = after.[b - !suffix - 1] do incr suffix done;
  b - !suffix

type staged = { destination : string; temporary : string; directories : string list }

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
    with exn -> discard {destination = path; temporary = ""; directories}; raise exn in
  let staged = {destination = path; temporary; directories} in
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

let install staged ~before ~after_install =
  (* Anything but the recorded text means the destination moved. *)
  (match[@warning "-4"] Workspace.read_path staged.destination, before with
   | Ok actual, Some before when Source.text actual = before -> ()
   | Error _, None when not (Sys.file_exists staged.destination) -> ()
   | _ -> refuse Destination_changed);
  let changed () = refuse Destination_changed in
  (match before with
   | Some _ -> Unix.rename staged.temporary staged.destination
   | None ->
       (* A new file is installed by a link, which fails if a file appeared
          there since the check, as an editor's save does without taking
          the commit lock; a rename would silently replace it. A file
          system without hard links falls back to the rename. *)
       (match Unix.link staged.temporary staged.destination with
        | () -> (try Unix.unlink staged.temporary with Unix.Unix_error _ -> ())
        | exception Unix.Unix_error (Unix.EEXIST, _, _) -> changed ()
        | exception Unix.Unix_error ((Unix.EPERM | Unix.EOPNOTSUPP | Unix.EMLINK | Unix.ENOSYS), _, _) ->
            if Sys.file_exists staged.destination then changed ();
            Unix.rename staged.temporary staged.destination));
  after_install ();
  sync_install staged

let sync_removal ~uri =
  let path = Workspace.path_of_uri uri in
  let descriptor = Unix.openfile (Filename.dirname path) [Unix.O_RDONLY; Unix.O_CLOEXEC] 0 in
  Fun.protect ~finally:(fun () -> Unix.close descriptor) (fun () -> Unix.fsync descriptor)

let remove ~uri ~before ~after_remove =
  let path = Workspace.path_of_uri uri in
  (* Anything but the recorded text means the source moved. *)
  (match[@warning "-4"] Workspace.read_path path with
   | Ok actual when Source.text actual = before -> ()
   | _ -> refuse Source_changed);
  Sys.remove path;
  after_remove ();
  sync_removal ~uri

(* The cleanup runs once all of an application's files are written and
   removed, so a directory that one of its destinations occupies holds that
   file and remains. Each surviving ancestor is synchronised, which makes
   durable the removal of the directory it held; one whose start directory
   is already gone, as on a retry, is synchronised again. An ancestor at
   which one walk stopped may be removed by a later walk, which then
   synchronises the ancestor holding it instead. *)
let remove_empty_directories workspace ~uris =
  let paths = List.sort_uniq String.compare (List.map Workspace.path_of_uri uris) in
  let removed, survivors = List.split (List.map (fun path ->
      let removed, survivor = Workspace.remove_empty_parents workspace path in
      removed, if survivor = Filename.dirname path then None else Some survivor) paths) in
  List.iter sync_directory (List.sort_uniq String.compare (List.filter_map Fun.id survivors)
                            |> List.filter Sys.file_exists);
  List.map Workspace.uri_of_path (List.concat removed)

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
   little. The pause is parked ({!Runtime_memory.parked}): an application
   waiting for the lock computes nothing, and the holder's checks may wait
   for a drained theory pool's compaction. *)
let longest_pause = 0.05

let rec pausing ~poll ~pause attempt =
  poll ();
  if not (attempt ()) then (
    Runtime_memory.parked (fun () -> Unix.sleepf pause);
    pausing ~poll ~pause:(Float.min longest_pause (2. *. pause)) attempt)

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
  (* Every root an application may write: this one, and with libraries the
     roots of the others written here. *)
  let writable = Workspace.writable_libraries workspace in
  let roots = Workspace.root workspace :: List.filter_map (fun (library, root) ->
      if List.mem library writable then Some root else None) (Workspace.library_roots workspace) in
  List.fold_left (fun removed root -> walk root removed) 0 (List.sort_uniq String.compare roots)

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
          refuse Key_conflict);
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

let record_limit = 1024 * 1024

let record_text ~key ~token ~status entries =
  J.encode ~max_bytes:record_limit (J.Object [
      "format", J.String "graded-commit-2"; "key", J.String key; "token", J.String token; "status", J.String status;
      "files", J.Array entries])

(* A text's digest, or null for an absent file. *)
let digest_value = Option.fold ~none:J.Null ~some:(fun text -> J.String (Workspace.digest text))

(* A file an application changed, by the digest of its new text, null when
   it removed the file. *)
let outcome_entry (uri, after) = J.Object ["uri", J.String uri; "digest", digest_value after]

(* A file an application is about to change, by the digests of its text
   before and after, either null for an absent file. *)
let intent_entry (uri, before, after) =
  J.Object ["uri", J.String uri; "digest", digest_value after; "before", digest_value before]

(* The intent is the largest record: every file, including a source removal
   for every move, with two digests each. Receipts record a subset of its
   files with one digest each. *)
let validate_record ~key ~token intents =
  try ignore (record_text ~key ~token ~status:"partial_or_refused" (List.map intent_entry intents)) with
  | J.Unencodable _ -> refuse Record_too_large

let collect_periodically workspace =
  let now = Unix.gettimeofday () in
  if due collections workspace ~now then ignore (collect ~now workspace)

let write_record workspace ~key ~token ~status entries =
  let path = record_path workspace key in
  let text = record_text ~key ~token ~status entries in
  let temporary, channel = Filename.open_temp_file ~temp_dir:(Filename.dirname path) ".graded-" ".tmp" in
  Fun.protect ~finally:(fun () -> close_out_noerr channel; if Sys.file_exists temporary then Sys.remove temporary) (fun () ->
      output_string channel text; flush channel; Unix.fsync (Unix.descr_of_out_channel channel);
      close_out channel; Unix.rename temporary path);
  sync_directory (Filename.dirname path);
  (* Collecting old records is housekeeping: the application is recorded. *)
  try collect_periodically workspace with Refusal.Refused _ | Sys_error _ | Unix.Unix_error _ -> ()

let record workspace ~key ~token ~status files =
  write_record workspace ~key ~token ~status (List.map outcome_entry files)

let record_intent workspace ~key ~token intents =
  write_record workspace ~key ~token ~status:"in_progress" (List.map intent_entry intents)

let clear_record workspace ~key =
  let path = record_path workspace key in
  if Sys.file_exists path then (Sys.remove path; sync_directory (Filename.dirname path))

(* The digest of a file's current text, [Some None] when it is absent, and
   [None] when that cannot be told without opening something that is not a
   regular file, such as a FIFO, whose opening could block, or when the file
   cannot be read. *)
let current_digest uri =
  let path = Workspace.path_of_uri uri in
  match Unix.stat path with
  | {Unix.st_kind = Unix.S_REG; _} ->
      (match Workspace.read_path path with
       | Ok source -> Some (Some (Workspace.digest (Source.text source)))
       | Error _ -> None)
  | {Unix.st_kind = Unix.(S_DIR | S_CHR | S_BLK | S_LNK | S_FIFO | S_SOCK); _} -> None
  | exception Unix.Unix_error (Unix.ENOENT, _, _) -> Some None
  | exception (Unix.Unix_error _ | Invalid_argument _) -> None

(* A recorded digest; only JSON null is an absent file. *)
let recorded_digest = function[@warning "-4"] J.Null -> None | value -> Some (J.as_string value)

let read_record workspace ~key =
  let path = record_path workspace key in
  if not (Sys.file_exists path) then None
  else
    (* A preceding record attempt may have renamed the synced file but
       failed to sync its directory. Do not replay success until that sync
       succeeds, including when the original token is no longer live. *)
    let () = sync_directory (Filename.dirname path) in
    let json = J.parse ~max_bytes:record_limit (In_channel.with_open_bin path In_channel.input_all) in
    if J.field "key" J.as_string json <> key then None else Some json

(* Where an interrupted application left a file: at its new text,
   [applied]; at its old text, [not_applied]; or [unknown], at neither, as
   when something else changed it since, or when the intent does not record
   its old text. *)
let outcome file =
  let current = current_digest (J.field "uri" J.as_string file) in
  if current = Some (J.field "digest" recorded_digest file) then "applied"
  else match J.member_opt "before" file with
    | Some before when current = Some (recorded_digest before) -> "not_applied"
    | Some _ | None -> "unknown"

let recorded workspace ~key =
  Option.map (fun json ->
      let status = J.field "status" J.as_string json in
      let files = J.field "files" (J.elements (fun file ->
          let uri = J.field "uri" J.as_string file and digest = J.field "digest" recorded_digest file in
          if status = "in_progress" then J.Object ["uri", J.String uri; "status", J.String (outcome file)]
          else
            J.Object (["uri", J.String uri; "status", J.String "applied";
                       "unchanged", J.Bool (current_digest uri = Some digest)]
                      @ if Option.is_none digest then ["removed", J.Bool true] else []))) json in
      J.field "token" J.as_string json, status, files) (read_record workspace ~key)

let settle workspace ~key ~status =
  Option.iter (fun json ->
      let applied = List.filter (fun file -> outcome file = "applied") (J.field "files" J.as_array json) in
      write_record workspace ~key ~token:(J.field "token" J.as_string json) ~status
        (List.map (fun file -> J.Object ["uri", J.member "uri" file; "digest", J.member "digest" file]) applied))
    (read_record workspace ~key)
