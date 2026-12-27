(** Whole-file writes by the command-line tools: a reader sees the old file or
    the new, a file keeps its mode and its symbolic link, an exclusive write
    never overwrites, and a failure leaves no temporary file behind. *)
open Check

let read path = In_channel.with_open_bin path In_channel.input_all
let entries directory = List.sort String.compare (Array.to_list (Sys.readdir directory))

let () =
  run "a write replaces a file whole, keeps its mode and leaves nothing beside it" (fun () ->
      let directory = temporary_directory "graded-atomic-file-" in
      let path = Filename.concat directory "report.json" in
      Atomic_file.write path "first";
      check "a new file holds the text" (read path = "first");
      Unix.chmod path 0o600;
      Atomic_file.write path "second";
      check "an existing file is replaced and keeps its permission bits"
        (read path = "second" && (Unix.stat path).st_perm = 0o600);
      check "no temporary file remains" (entries directory = ["report.json"]));
  run "a write through a symbolic link replaces the target and keeps the link" (fun () ->
      let directory = temporary_directory "graded-atomic-link-" in
      let target = Filename.concat directory "target.grd" and link = Filename.concat directory "link.grd" in
      Atomic_file.write target "old";
      Unix.symlink "target.grd" link;
      Atomic_file.write link "new";
      check "the link still links and the target holds the text"
        ((Unix.lstat link).st_kind = Unix.S_LNK && read target = "new"));
  run "an exclusive write never overwrites and leaves no partial file" (fun () ->
      let directory = temporary_directory "graded-atomic-exclusive-" in
      let path = Filename.concat directory "refutation" in
      Atomic_file.write ~exclusive:true path "proof";
      check "the first creates the file" (read path = "proof");
      check "the second is refused"
        (match Atomic_file.write ~exclusive:true path "other" with
         | () -> false
         | exception Unix.Unix_error (Unix.EEXIST, _, _) -> true);
      check "the first file is intact and no temporary file remains"
        (read path = "proof" && entries directory = ["refutation"]));
  run "a write into a directory that does not exist fails cleanly" (fun () ->
      let directory = temporary_directory "graded-atomic-missing-" in
      check "the failure is a file-system error"
        (match Atomic_file.write (Filename.concat directory "absent/report") "x" with
         | () -> false
         | exception (Sys_error _ | Unix.Unix_error _) -> true);
      check "nothing was created" (entries directory = []));
  finish ()
