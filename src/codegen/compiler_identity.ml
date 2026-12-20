[@@@warning "+4"]

open Graded
module J = Graded_wire.Json
type t = {path : string; device : int; inode : int; bytes : int;
          modified : float; changed : float; permissions : int; digest : string}
let equal first last = first = last
let describe snapshot = snapshot.path ^ " (BLAKE2b-256 " ^ snapshot.digest ^ ")"
exception Refused of string
let same_stat (first : Unix.stats) (last : Unix.stats) =
  first.st_kind = last.st_kind && first.st_dev = last.st_dev && first.st_ino = last.st_ino &&
  first.st_size = last.st_size && first.st_mtime = last.st_mtime && first.st_ctime = last.st_ctime &&
  first.st_perm = last.st_perm
let capture ?control ?(seconds = 5.) invocation =
  if not (Float.is_finite seconds) || seconds <= 0. then invalid_arg "compiler snapshot timeout must be positive and finite";
  let control = Search_control.resolve control in
  let deadline = Deadline.after seconds in
  let poll () =
    Search_control.step control;
    if Deadline.expired deadline then raise (Refused "observed entrypoint snapshot exceeded its deadline") in
  Search_control.observe control @@ fun () -> try
    poll ();
    let path = Unix.realpath invocation in
    let descriptor = Unix.openfile invocation [Unix.O_RDONLY; Unix.O_CLOEXEC; Unix.O_NONBLOCK] 0 in
    let channel = Unix.in_channel_of_descr descriptor in
    Fun.protect ~finally:(fun () -> close_in_noerr channel) (fun () ->
      let before = Unix.fstat descriptor in
      if before.st_kind <> Unix.S_REG then raise (Refused "observed entrypoint is not a regular file");
      if before.st_size > 256 * 1024 * 1024 then raise (Refused "observed entrypoint exceeds the 256 MiB snapshot limit");
      Unix.access invocation [Unix.X_OK];
      let contents = Buffer.create (min before.st_size 65_536) and buffer = Bytes.create 65_536 in
      let remaining = ref before.st_size in
      while !remaining > 0 do
        poll ();
        let count = input channel buffer 0 (min !remaining (Bytes.length buffer)) in
        if count = 0 then raise (Refused "observed entrypoint was truncated during its snapshot");
        Buffer.add_subbytes contents buffer 0 count;
        remaining := !remaining - count
      done;
      poll ();
      let digest = Digest.BLAKE256.(to_hex (string (Buffer.contents contents))) in
      poll ();
      if path <> Unix.realpath invocation || not (same_stat before (Unix.fstat descriptor))
        || not (same_stat before (Unix.stat invocation)) then
        raise (Refused "observed entrypoint changed while its snapshot was captured");
      Ok {path; device = before.st_dev; inode = before.st_ino; bytes = before.st_size;
          modified = before.st_mtime; changed = before.st_ctime; permissions = before.st_perm; digest})
  with
  | Refused message -> Error [Problem.make Problem.CompilerIdentity (invocation ^ ": " ^ message)]
  | Unix.Unix_error (error, operation, path) -> Error [Problem.make Problem.CompilerIdentity
      (operation ^ " " ^ path ^ ": " ^ Unix.error_message error)]
  | Sys_error message -> Error [Problem.make Problem.CompilerIdentity message]
let json snapshot = J.Object ["scope", J.String "observed-entrypoint-snapshot";
  "path", J.String snapshot.path; "device", J.integer snapshot.device; "inode", J.integer snapshot.inode;
  "bytes", J.integer snapshot.bytes; "modifiedSeconds", J.Number (Printf.sprintf "%.17g" snapshot.modified);
  "changedSeconds", J.Number (Printf.sprintf "%.17g" snapshot.changed); "permissions", J.integer snapshot.permissions;
  "digestAlgorithm", J.String "BLAKE2b-256"; "digest", J.String snapshot.digest;
  "delegatedCompilerObserved", J.Bool false; "executedBytesAttested", J.Bool false]
