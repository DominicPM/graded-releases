[@@@warning "+4"]

module J = Graded_wire.Json

(* Checkpoints are durable source artifacts, not conversation payloads. Keep
   generated files private, never overwrite a caller-selected path, and bound
   both serialization and reads before replay enters the prover. *)
let limit = 16 * 1024 * 1024
let node_limit = 100_000

(* Use the same value and nesting limits for saving and restoring. Checking
   the encoded text without retaining its members avoids a second copy of the
   recipe and guarantees that every saved file can be parsed on restore. *)
let validate text =
  try ignore (J.members ~max_bytes:limit ~max_nodes:node_limit [] text) with
  | J.Error {offset; message} -> Tool_failure.invalid_argument (Printf.sprintf "invalid checkpoint JSON at byte %d: %s" offset message)

let save workspace recipe =
  let text = J.encode ~max_bytes:limit recipe in
  validate text;
  let directory = Workspace.state_directory workspace "checkpoints" in
  let path, channel = Filename.open_temp_file ~temp_dir:directory ~mode:[Open_binary] "proof-" ".json" in
  let saved = ref false in
  Fun.protect ~finally:(fun () -> close_out_noerr channel; if not !saved then Sys.remove path) (fun () ->
      output_string channel text; flush channel; Unix.fsync (Unix.descr_of_out_channel channel);
      close_out channel;
      let sync path =
        let descriptor = Unix.openfile path [Unix.O_RDONLY; Unix.O_CLOEXEC] 0 in
        Fun.protect ~finally:(fun () -> Unix.close descriptor) (fun () -> Unix.fsync descriptor) in
      let state = Filename.dirname directory in
      List.iter sync [directory; state; Filename.dirname state];
      saved := true);
  J.Object ["status", J.String "saved"; "checkpointPath", J.String path; "bytes", J.integer (String.length text)]

let read path =
  if Filename.is_relative path then Tool_failure.invalid_argument "checkpointPath must be absolute";
  let descriptor = Unix.openfile path [Unix.O_RDONLY; Unix.O_NONBLOCK; Unix.O_CLOEXEC] 0 in
  let stat, channel = try
      let stat = Unix.fstat descriptor in
      if stat.st_kind <> Unix.S_REG then Tool_failure.invalid_argument "checkpointPath must name a regular file";
      if stat.st_size > limit then Tool_failure.invalid_argument "checkpoint exceeds 16 MiB";
      stat, Unix.in_channel_of_descr descriptor
    with exn -> Unix.close descriptor; raise exn in
  Fun.protect ~finally:(fun () -> close_in_noerr channel) (fun () ->
      let text = try really_input_string channel stat.st_size with End_of_file ->
        Graded.Refusal.refuse "checkpoint changed while reading" in
      (try ignore (input_char channel); Graded.Refusal.refuse "checkpoint changed while reading" with End_of_file -> ());
      try J.parse ~max_bytes:limit ~max_nodes:node_limit text with J.Error {offset; message} ->
        Tool_failure.invalid_argument (Printf.sprintf "invalid checkpoint JSON at byte %d: %s" offset message))

let collect workspace ~older_than_days =
  if older_than_days < 1 then Tool_failure.invalid_argument "olderThanDays must be positive";
  let directory = Workspace.state_directory workspace "checkpoints" in
  let cutoff = Unix.gettimeofday () -. float_of_int older_than_days *. 86400. in
  Array.fold_left (fun removed name ->
      if not (String.starts_with ~prefix:"proof-" name && Filename.check_suffix name ".json") then removed
      else let path = Filename.concat directory name in
        (* Only an old regular file of ours is removed. *)
        match[@warning "-4"] Unix.lstat path with
        | {st_kind = Unix.S_REG; st_uid; st_mtime; _} when st_uid = Unix.getuid () && st_mtime < cutoff ->
            Sys.remove path; removed + 1
        | _ -> removed) 0 (Sys.readdir directory)
