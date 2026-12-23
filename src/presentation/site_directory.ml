[@@@warning "+4"]

(** Publication of complete site directories; see the interface. *)
module File_tree = Graded_host.File_tree
module Json = Graded_wire.Json

let marker = ".graded-html"

(* The device and inode of [path], which stay with it when it is renamed. *)
let identity path =
  let stat = Unix.lstat path in
  Printf.sprintf "%d:%d" stat.Unix.st_dev stat.Unix.st_ino

(* Whether a file is owned by this user and closed to everyone else. Windows
   has no POSIX owner or permission bits, so there only the user's profile
   protects it. *)
let owned_privately (stat : Unix.stats) =
  Sys.win32 || (stat.st_uid = Unix.getuid () && stat.st_perm land 0o077 = 0)

(* Whether a process with this ID is running; one of another user's is not
   ours to judge, and raises. *)
let running pid =
  match Unix.kill pid 0 with
  | () -> true
  | exception Unix.Unix_error (Unix.ESRCH, _, _) -> false

let abandoned_after = 7. *. 24. *. 3600.

let abandoned ~pid ~since =
  Unix.gettimeofday () -. since > abandoned_after || not (try running pid with Unix.Unix_error _ -> true)

(* A stage is named by its prefix, then the ID of the process writing it
   and a dash, so that one left by a process killed outright is known as
   abandoned once that process has gone. Its modification time is no
   earlier than its making. *)
let stage ~prefix output =
  let parent = Unix.realpath (Filename.dirname output) and named = prefix ^ "-" in
  Array.iter (fun name ->
      if String.starts_with ~prefix:named name then
        let rest = String.sub name (String.length named) (String.length name - String.length named) in
        match Option.bind (String.index_opt rest '-') (fun dash -> int_of_string_opt (String.sub rest 0 dash)) with
        | Some pid when pid > 0 && pid <> Unix.getpid () ->
            let path = Filename.concat parent name in
            (match Unix.lstat path with
             | stat when stat.st_kind = Unix.S_DIR && (Sys.win32 || stat.st_uid = Unix.getuid ())
                         && abandoned ~pid ~since:stat.st_mtime ->
                 (try File_tree.remove path with Unix.Unix_error _ | Sys_error _ -> ())
             | _ | exception Unix.Unix_error _ -> ())
        | Some _ | None -> ())
    (try Sys.readdir parent with Sys_error _ -> [||]);
  Filename.temp_dir ~temp_dir:parent (named ^ string_of_int (Unix.getpid ()) ^ "-") ""

let site ?(empty = false) directory =
  if not (File_tree.exists directory) then Publication_error.fail (directory ^ ": there is no such directory");
  if (Unix.lstat directory).Unix.st_kind <> Unix.S_DIR then
    Publication_error.fail (directory ^ ": publication requires a real directory, not a symlink");
  if not (empty && Sys.readdir directory = [||]) then begin
    let found = Filename.concat directory marker in
    if not (File_tree.exists found) || (Unix.lstat found).Unix.st_kind <> Unix.S_REG then
      Publication_error.fail (Printf.sprintf "%s: not a site written by graded_cli html, which has a regular %s file" directory marker)
  end

let validate_output output = if File_tree.exists output then site ~empty:true output

(* The receipt beside the output records a publication in progress. *)
let receipt ~output ~previous ~stage =
  Json.encode (Json.Object [
      "schema", Json.integer 1; "output", Json.String output; "pid", Json.integer (Unix.getpid ());
      "previous", (match previous with Some identity -> Json.String identity | None -> Json.Null);
      "stageId", Json.String stage])

(* The process, previous site and stage a receipt records, if it is one. *)
let read_receipt ~output text =
  match Json.as_object (Json.parse text) with
  | members ->
      (* Only a complete record of the right types is a stage. *)
      (match[@warning "-4"] List.assoc_opt "schema" members, List.assoc_opt "output" members, List.assoc_opt "pid" members,
             List.assoc_opt "previous" members, List.assoc_opt "stageId" members with
       | Some (Json.Number "1"), Some (Json.String written), Some pid, Some previous, Some (Json.String stage)
         when written = output ->
           (match Json.as_integer pid, previous with
            | pid, Json.Null when pid > 0 -> Some (pid, None, stage)
            | pid, Json.String previous when pid > 0 -> Some (pid, Some previous, stage)
            | _ -> None
            | exception Json.Schema _ -> None)
       | _ -> None)
  | exception (Json.Error _ | Json.Schema _) -> None

let preflight ~stage ~output =
  let parent = Unix.realpath (Filename.dirname output) in
  let output = Filename.concat parent (Filename.basename output) in
  site stage;
  let stage = Unix.realpath stage in
  if Filename.dirname stage <> parent || stage = output then Publication_error.fail "publication requires a distinct sibling staging directory";
  validate_output output;
  stage, output

let write_all descriptor text =
  let rec from offset =
    if offset < String.length text then from (offset + Unix.write_substring descriptor text offset (String.length text - offset)) in
  from 0

let publish ?(rename = Unix.rename) ~stage ~output () =
  let stage, output = preflight ~stage ~output in
  let backup = output ^ ".graded-backup" in
  let lock = output ^ ".graded-publish" in
  let recovering = lock ^ "-recovery" in
  if List.mem stage [backup; lock; recovering] then Publication_error.fail "staging directory occupies a publication recovery path";
  (* The identity of the site at the output, or None if there is none. *)
  let prior () = if File_tree.exists output then (site ~empty:true output; Some (identity output)) else None in
  (* Finish or undo the publication whose receipt is [lock], if the process
     that wrote it has stopped and nothing has moved since. *)
  let recover () =
    let stat = Unix.lstat lock in
    if stat.Unix.st_kind <> Unix.S_REG || not (owned_privately stat) then Publication_error.fail (lock ^ ": unsafe publication receipt");
    let token = identity lock in
    match read_receipt ~output (In_channel.with_open_bin lock In_channel.input_all) with
    | None -> Publication_error.fail (lock ^ ": unknown publication receipt; no files were removed")
    | Some (pid, previous, stage_id) ->
        if not (abandoned ~pid ~since:stat.st_mtime) then Publication_error.fail (output ^ ": another publication is active");
        let current = prior () in
        if File_tree.exists backup then begin
          (* Its recorded identity proves it the previous site; its marker
             may be gone, if deleting it was what stopped. *)
          if (Unix.lstat backup).Unix.st_kind <> Unix.S_DIR then Publication_error.fail (backup ^ ": publication requires a real directory, not a symlink");
          if Some (identity backup) <> previous || (current <> None && current <> Some stage_id) then
            Publication_error.fail (output ^ ": recovery paths changed; no files were removed");
          if current = None then rename backup output else File_tree.remove backup
        end else if current <> previous && current <> Some stage_id then
          Publication_error.fail (output ^ ": recovery destination changed; no files were removed");
        if identity lock <> token then Publication_error.fail (lock ^ ": publication receipt changed during recovery");
        Unix.unlink lock in
  if File_tree.exists recovering then Publication_error.fail (recovering ^ ": active or interrupted recovery; retained for inspection");
  if File_tree.exists lock then begin
    let guard = Unix.openfile recovering [Unix.O_WRONLY; Unix.O_CREAT; Unix.O_EXCL] 0o600 in
    Fun.protect ~finally:(fun () -> Unix.close guard; Unix.unlink recovering) recover
  end;
  let descriptor = Unix.openfile lock [Unix.O_WRONLY; Unix.O_CREAT; Unix.O_EXCL] 0o600 in
  let recorded = ref false and recoverable = ref true in
  Fun.protect ~finally:(fun () ->
      if not !recorded then Unix.close descriptor;
      if !recoverable then Unix.unlink lock) (fun () ->
      if File_tree.exists recovering then Publication_error.fail (output ^ ": recovery is active; publication refused");
      if File_tree.exists backup then Publication_error.fail (backup ^ ": unrecorded backup; no files were removed");
      let previous = prior () in
      write_all descriptor (receipt ~output ~previous ~stage:(identity stage));
      recorded := true;
      Unix.close descriptor;
      (* A temporary stage starts private; the installed site keeps the old
         directory's access mode, or the usual public-directory mode. *)
      Unix.chmod stage (match previous with None -> 0o755 | Some _ -> (Unix.stat output).Unix.st_perm);
      if previous <> None then rename output backup;
      (match rename stage output with
       | () -> ()
       | exception error ->
           if previous <> None then begin
             match rename backup output with
             | () -> ()
             | exception rollback ->
                 recoverable := false;
                 Publication_error.fail (Printf.sprintf "%s: installation failed (%s), and rollback failed (%s); backup retained at %s"
                     output (Printexc.to_string error) (Printexc.to_string rollback) backup)
           end;
           raise error);
      if previous <> None then begin
        (* Keep the receipt if the old site cannot be deleted, so that the
           next publication finishes the job. *)
        recoverable := false;
        File_tree.remove backup;
        recoverable := true
      end)
