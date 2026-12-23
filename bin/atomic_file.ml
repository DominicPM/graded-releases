(** Writing a whole file atomically; see the interface. *)

(* Flushing a directory makes a rename or link in it durable. Not every file
   system allows it, and a failure here does not undo the write. *)
let sync_directory directory =
  match Unix.openfile directory [Unix.O_RDONLY; Unix.O_CLOEXEC] 0 with
  | descriptor ->
      Fun.protect ~finally:(fun () -> Unix.close descriptor) (fun () ->
          try Unix.fsync descriptor with Unix.Unix_error _ -> ())
  | exception Unix.Unix_error _ -> ()

let write ?(exclusive = false) path text =
  let path = if exclusive then path else match Unix.realpath path with
    | resolved -> resolved
    | exception Unix.Unix_error (Unix.ENOENT, _, _) -> path in
  let directory = Filename.dirname path in
  let mode = match Unix.stat path with
    | stat -> stat.st_perm
    | exception Unix.Unix_error _ ->
        (* The mode a new file gets from the umask. *)
        let mask = Unix.umask 0 in
        ignore (Unix.umask mask);
        0o666 land lnot mask in
  let temporary, channel = Filename.open_temp_file ~mode:[Open_binary] ~temp_dir:directory ".graded-" ".tmp" in
  Fun.protect ~finally:(fun () -> close_out_noerr channel; try Sys.remove temporary with Sys_error _ -> ()) (fun () ->
      output_string channel text;
      flush channel;
      Unix.fsync (Unix.descr_of_out_channel channel);
      Unix.fchmod (Unix.descr_of_out_channel channel) mode;
      close_out channel;
      if exclusive then Unix.link temporary path else Unix.rename temporary path;
      sync_directory directory)
