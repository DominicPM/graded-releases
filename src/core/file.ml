[@@@warning "+4"]

(** File-system helpers; see the interface. *)

let rec make_directory path =
  if Sys.file_exists path then (
    if not (Sys.is_directory path) then raise (Sys_error (path ^ ": exists and is not a directory")))
  else (
    make_directory (Filename.dirname path);
    try Sys.mkdir path 0o755 with Sys_error _ when Sys.file_exists path && Sys.is_directory path -> ())
