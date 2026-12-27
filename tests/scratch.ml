(* Private scratch directories for the tests and their helpers. *)

let rec remove path =
  match Unix.lstat path with
  | { Unix.st_kind = Unix.S_DIR; _ } ->
      Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path);
      Unix.rmdir path
  | _ -> Sys.remove path
  | exception Unix.Unix_error (Unix.ENOENT, _, _) -> ()

(* [Filename.temp_dir] creates the directory with mode 0o700, retrying under
   another name when one exists, where removing a temporary file to put a
   directory in its place would leave the name free for another process. *)
let fresh prefix = Unix.realpath (Filename.temp_dir prefix "")

let directory prefix =
  let directory = fresh prefix in
  at_exit (fun () -> remove directory);
  directory

let within prefix f =
  let directory = fresh prefix in
  Fun.protect ~finally:(fun () -> remove directory) (fun () -> f directory)
