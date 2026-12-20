(** Filesystem entries examined and removed without following symbolic
    links. *)

let exists path = try ignore (Unix.lstat path); true with Unix.Unix_error (Unix.ENOENT, _, _) -> false

let rec remove path =
  if (Unix.lstat path).Unix.st_kind = Unix.S_DIR then (
    Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path);
    Unix.rmdir path)
  else Unix.unlink path
