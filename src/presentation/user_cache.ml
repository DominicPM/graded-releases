[@@@warning "+4"]

(** The user's private caches; see the interface. *)

let directory name =
  let absolute variable = match Sys.getenv_opt variable with
    | Some path when not (Filename.is_relative path) -> Some path
    | Some _ | None -> None in
  let base = match absolute "XDG_CACHE_HOME" with
    | Some base -> Some base
    | None -> Option.map (fun home ->
        let library = Filename.concat home "Library/Caches" in
        if Sys.file_exists library && Sys.is_directory library then library else Filename.concat home ".cache")
        (absolute "HOME") in
  Option.map (fun base -> Filename.concat (Filename.concat base "graded") name) base

let private_directory ~what directory =
  (match Unix.lstat directory with
   | exception Unix.Unix_error (Unix.ENOENT, _, _) ->
       Graded_core.File.make_directory (Filename.dirname directory);
       (try Unix.mkdir directory 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ())
   | _ -> ());
  let stat = Unix.lstat directory in
  if stat.st_kind <> Unix.S_DIR then Error (Printf.sprintf "%s: %s is not a directory" directory what)
  else if stat.st_uid <> Unix.getuid () then Error (Printf.sprintf "%s: %s belongs to another user" directory what)
  else if stat.st_perm land 0o022 <> 0 then Error (Printf.sprintf "%s: %s is writable by other users" directory what)
  else Ok ()
